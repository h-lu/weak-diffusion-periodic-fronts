module
public import Solutions.EndMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform bound for the ratio of pressure mismatch to exterior norm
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

theorem interpolate (hx : 100 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a ≤ 12*X) (hu : a ≤ 288*b + 51200*b^2) :
    a ≤ 813 * √X * b := by
  have hs : 10 ≤ √X := (Real.le_sqrt (by norm_num) (by linarith only [hx])).mpr
    (by linarith only [hx])
  have he := mul_le_mul_of_nonneg_right hs hb
  rcases le_or_gt a (288*b) with hh|hh
  · linarith only [he,hh,hb]
  have hf : (a-288*b)^2 ≤ 51200*a*b^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu ha,mul_nonneg hb (sub_nonneg.mpr hh.le)]
  have hg : a-288*b ≤ 784 * √X * b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith only [hx])]
    linarith only [hf,mul_le_mul_of_nonneg_right hl (sq_nonneg b),
      mul_nonneg ha (sq_nonneg b)]
  linarith only [hg,he,hb]

variable (h : Regime d f w)
include h

theorem Regime.quadratic :
    let b := TrialFlow.trial d f w
    |project d f w - center d f w| ≤ 288*b.No + 51200*b.No^2 := by
  dsimp only
  have hp := project_pos h.valid h.speed
  by_cases he : project d f w = center d f w
  · rw [he,sub_self,abs_zero]
    have ho := CutCost.No_nonneg d f w
    positivity
  have hh := total_cost h.near h.valid h.speed h.regular h.small hp (h.short he)
  exact (mul_le_mul_iff_right₀ (mul_pos hp h.near.1)).mp ((h.integral_deficit he).trans hh)

theorem Regime.mismatch :
    |project d f w - center d f w| ≤
      813 * √(distance (f.z sLow)) * (TrialFlow.trial d f w).No := by
  have hp := project_pos h.valid h.speed
  have hc := center_pos h.near h.valid h.speed
  exact interpolate h.far (abs_nonneg _) (CutCost.No_nonneg d f w)
    (bounded_diff ⟨hp.le,h.project_bounds.2⟩ ⟨hc.le,h.center_bounds.2⟩) h.quadratic

omit h in
theorem peak_mismatch (hp : Recur.Peak d w G) (hg : gap d ≤ 1/2)
    (hx : 100 ≤ distance ((G 0).z sLow)) :
    |project d (G 0) w - center d (G 0) w| ≤
      813 * √(distance ((G 0).z sLow)) * (TrialFlow.trial d (G 0) w).No :=
  (peak_regime hp hg hx).mismatch

end EndGap

end PeriodicFronts
