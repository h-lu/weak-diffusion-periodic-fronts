module
public import Solutions.EndOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise compensation of large widths by the derivative of the transform
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def damp (p t : ℝ) := (p/(p+t))^2

theorem damp_bounds (hp : 0 < p) (ht : 0 < t) : damp p t ∈ Icc (0:ℝ) 1 := by
  have hu := (div_le_one (add_pos hp ht)).mpr (le_add_of_nonneg_right ht.le)
  exact ⟨sq_nonneg _,pow_le_one₀ (by positivity) hu⟩

theorem damp_scaled (hp : 0 < p) (ht : 0 < t) :
    (p+t) * damp p t ^ 2 ≤ p := by
  have hu := (div_le_one (add_pos hp ht)).mpr (le_add_of_nonneg_right ht.le)
  have hv := mul_le_of_le_one_right (show 0 ≤ p/(p+t) by positivity) hu
  rw [← sq] at hv
  have hh := damp_bounds hp ht
  have ha : damp p t ^ 2 ≤ p/(p+t) := by
    rw [sq]
    exact (mul_le_of_le_one_right hh.1 hh.2).trans hv
  rw [mul_comm]
  exact (le_div_iff₀ (add_pos hp ht)).mp ha

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem global_width (hg : gap d ≤ 1/2) (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    (TrialFlow.trial d f w).W y p ≤ 4*(1-y) + 64*p*gap d := by
  rcases le_or_gt (p*capLength d) (1/16) with hk|hk
  · linarith only [local_width hn hf hw hp hy hk,mul_pos hp hn.1]
  have hh := mul_le_mul_of_nonneg_right hk.le (cap_mem hn).1
  have hl := mul_le_mul_of_nonneg_left (cap_sq hn hg) hp.le
  linarith only [(W_bounds hn hf hw hp hy).2.2,hh,hl,hy.2]

theorem damped_width (hg : gap d ≤ 1/2) (hp : 0 < p)
    (hs : 1-f.z sLow ≤ 4*p*gap d) (ht : 0 < t) (hy : y ∈ Icc (f.z sLow) 1) :
    (TrialFlow.trial d f w).W y t * damp p t ^ 2 ≤ 80*p*gap d := by
  have he : (TrialFlow.trial d f w).W y t ≤ 80 * (p+t) * gap d := by
    linarith only [global_width hn hf hw hg ht hy,hy.1,hs,mul_pos hp hn.1,mul_pos ht hn.1]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (damp p t)),
    mul_le_mul_of_nonneg_right (damp_scaled hp ht) hn.1.le]

end EndGap

end PeriodicFronts
