module
public import Solutions.SweepDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform and quadratic logarithmic enclosures for normalized pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem gain_lower (hv : 0 < v) :
    525/548*ell f v ≤ gain f w v := by
  apply le_of_mul_le_mul_right _ (time_pos hf hw)
  linarith only [gain_exact hf hw hv,late_extra hf hw hv,
    mul_le_mul_of_nonneg_left (late_time hf hw) (ell_pos hf hv).le,
    mul_nonneg (early_pos (fun _ hs => extra_pos hf hv hs) w) (reach_pos hf).le]

theorem gain_upper (hv : 0 < v) (hC : 0 ≤ C)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, extra f v (Cubic.level t) ≤ C) :
    gain f w v ≤ ell f v + C/5 := by
  apply le_of_mul_le_mul_right _ (time_pos hf hw)
  linarith only [gain_exact hf hw hv,
    mul_le_mul_of_nonneg_right (early_upper hw (extra_cont hf hv) hC hc) (reach_pos hf).le,
    mul_nonneg (late_pos (fun _ hs => extra_pos hf hv hs) w) (reach_pos hf).le,
    mul_le_mul_of_nonneg_right (time_lower hf hw) hC]

theorem gain_linear (hv : 0 < v) :
    gain f w v ≤ 6/5*ell f v := by
  refine le_trans (gain_upper hf hw hv (ell_pos hf hv).le (fun _ ht =>
    (extra_linear hf hv ht).trans (mul_le_of_le_one_right (ell_pos hf hv).le
      (sub_le_self _ ht.1)))) ?_
  linarith only

theorem gain_quad (hv : 0 < v) :
    gain f w v ≤ ell f v + ell f v^2/40 := by
  refine le_trans (gain_upper (C := ell f v^2/8) hf hw hv (by positivity)
    (fun _ ht => extra_quad hf hv (Cubic.level_mem ht))) ?_
  linarith only

def lowerLog (q : ℝ) := max (5/6*q) (2*q/(1+√(1+q/10)))

omit hf hw in
theorem quadratic_root (hl : 0 ≤ l) (hq : 0 < q)
    (he : q ≤ l + l^2/40) : 2*q/(1+√(1+q/10)) ≤ l := by
  have hp : 0 < 1+√(1+q/10) := by positivity
  rw [div_le_iff₀ hp]
  have hm := Real.sq_sqrt (show 0 ≤ 1+q/10 by positivity)
  by_contra! hu
  have ha := mul_nonneg hl (Real.sqrt_nonneg (1+q/10))
  have hb := pow_lt_pow_left₀ (show l*√(1+q/10) < 2*q-l by linarith only [hu]) ha
    (by decide : 2 ≠ 0)
  linarith only [hb,congrArg (l^2 * ·) hm,mul_le_mul_of_nonneg_left he hq.le]

theorem pressure_range (hv : 0 < v) (he : gain f w v = q) (hq : 0 < q) :
    ell f v ∈ Icc (lowerLog q) (548/525*q) := by
  refine ⟨max_le ?_ (quadratic_root (ell_pos hf hv).le hq
    (he.ge.trans (gain_quad hf hw hv))),?_⟩
  · linarith only [gain_linear hf hw hv,he]
  linarith only [gain_lower hf hw hv,he]

end Sweep

end PeriodicFronts
