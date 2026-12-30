module
public import Solutions.HighBelowWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure jump when projection lies below the center
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Zone d f w)
include h
variable (hp : TrialFlow.project d f w < center d f w)
include hp

theorem Zone.below_amount :
    8*gap d * |TrialFlow.project d f w - center d f w| ≤ JointMass.cost d f w := by
  have hm := GeometricLoss.center_cost h.near h.valid h.speed h.pivot_factor
  have hx := (order_below h.near h.valid h.speed hp).1
  have hg := h.near.1
  have hd : 79/10*gap d ≤ JointMass.radius d f w := by
    rw [JointMass.radius,min_eq_right (sub_le_sub_left hx _)]
    linarith only [hm,mul_le_mul_of_nonneg_right ((h.below_price hp).trans hp.le) hg.le,hg]
  have ht : 8*gap d ≤ gap d + 2*JointMass.radius d f w*scaledMass d := by
    linarith only [mul_le_mul hd h.mass.1 (by norm_num) (JointMass.radius_pos h.near h.valid h.speed).le,hg]
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg two_pos.le (JointMass.radius_pos h.near h.valid h.speed).le)
      (JointMass.mismatch_nonneg h.near h.valid h.speed)))

theorem Zone.below_room :
    LowerPrice.allowance d f w (TrialFlow.project d f w) ≤ 2*LowerPrice.length f := by
  have hh := LowerPrice.required_le h.near h.valid h.speed hp (TrialFlow.project d f w)
  rw [LowerPrice.required,sub_self,mul_zero,add_zero] at hh
  exact sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mul_nonneg
    (add_nonneg zero_le_one (h.valid.level low_band).1)
    ((JointMass.cost_nonneg h.near h.valid h.speed).trans hh)))

theorem Zone.below :
    |TrialFlow.project d f w - center d f w| ≤ 27/100*(TrialFlow.trial d f w).No := by
  have hf := h.valid
  have hw := h.speed
  have hq := project_pos hf hw
  have hz := hf.level low_band
  have hr := LowerPrice.length_pos hf
  have hg := h.near.1
  have hl := CutCost.project_below hf hw hp (right_mem_Icc.mpr hz.1)
  have hi := LowerPrice.shift_estimate h.near hf hw h.regular hp le_rfl hl
  rw [LowerPrice.required,sub_self,mul_zero,add_zero] at hi
  have hv := CutCost.No_nonneg d f w
  have he := mul_le_mul_of_nonneg_right (mul_le_mul (h.below_room hp) (h.below_tariff hp)
    (sqrt_nonneg _) (mul_nonneg two_pos.le hr.le)) hv
  have hy : 199/100 ≤ 1+f.z sLow := by linarith only [h.crossing]
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hy (h.below_amount hp)
    (mul_nonneg (by positivity) (abs_nonneg _)) (by linarith only [h.crossing]))
    (mul_pos hq hr).le
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hq hr) hg)
  linarith only [hu,hi,he,mul_nonneg (mul_pos (mul_pos hq hr) hg).le hv]

end HighZone

end PeriodicFronts
