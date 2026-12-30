module
public import Solutions.SweepBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The cost of the short difference using only the late first moment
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

variable {F : ℝ → ℝ}

theorem root_line (ht : t ≤ 1) (hC : 0 ≤ C)
    (hu : u^2 ≤ ((45/100)/(387/1000))*(1-t)*C^2) :
    |u| ≤ C*(1/6+1745/1000*(1-t)) := by
  have hy := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg C)
  have hs := sq_nonneg (C*(1/6-1745/1000*(1-t)))
  have hh : u^2 ≤ (C*(1/6+1745/1000*(1-t)))^2 := by linarith only [hu,hy,hs]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hh)
    (mul_nonneg hC (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))))

theorem gap_bound (hw : Speed w) (hF : ContinuousOn F band) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 387/1000 ≤ t →
      (F sHigh - F (Cubic.level t))^2 ≤ ((45/100)/(387/1000))*(1-t)*C^2) :
    |localGap w F| ≤ 8/100*C := by
  obtain ⟨hi,he⟩ := Reset.charge_int (a₁ := 0) (a₂ := 0) (b₁ := 1/6)
    (b₂ := 1745/1000) hw le_rfl le_rfl (by norm_num) (by norm_num)
  have hu := late_int (F := fun s => F sHigh-F s) hw (continuousOn_const.sub hF)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hC).trans (by linarith only [hC]))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hu.abs (hi.const_mul _)
    (fun t ht => ?_)
  dsimp only [Reset.charge]
  rw [abs_mul,abs_of_nonneg (Cubic.nPlus_nonneg w t)]
  rcases lt_or_ge t (387/1000) with hl|hl
  · rw [Cubic.plus_zero hw ⟨ht.1,hl⟩]
    simp
  have hh := root_line ht.2.le hC (h _ (Ioo_subset_Icc_self ht) hl)
  linarith only [mul_le_mul_of_nonneg_right hh (Cubic.nPlus_nonneg w t)]

end Sweep

end PeriodicFronts
