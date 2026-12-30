module
public import Solutions.LongGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior norm covers a displacement below the centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Region d f w)
include h


theorem Region.lower_jump (hp : TrialFlow.project d f w < center d f w) :
    |TrialFlow.project d f w - center d f w| ≤ 2*(TrialFlow.trial d f w).No := by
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
  have he := mul_le_mul_of_nonneg_right (mul_le_mul (h.lower_room hp) (h.lower_tariff hp)
    (sqrt_nonneg _) (mul_nonneg two_pos.le hr.le)) hv
  have hx := (order_below h.near hf hw hp).1
  have hc : 90 ≤ center d f w := h.project_large.trans hp.le
  have hd : 45*gap d ≤ JointMass.radius d f w := by
    rw [JointMass.radius,min_eq_right (sub_le_sub_left hx _)]
    linarith only [pivot_length h.near hf hw,mul_le_mul_of_nonneg_right hc hg.le]
  have ht : 34*gap d ≤ gap d + 2*JointMass.radius d f w*scaledMass d := by
    linarith only [mul_le_mul hd h.mass (by norm_num) (JointMass.radius_pos h.near hf hw).le,hg]
  have ha : 34*gap d * |TrialFlow.project d f w - center d f w| ≤ JointMass.cost d f w :=
    (mul_le_mul_of_nonneg_right ht
    (abs_nonneg (TrialFlow.project d f w - center d f w))).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg two_pos.le (JointMass.radius_pos h.near hf hw).le)
        (JointMass.mismatch_nonneg h.near hf hw)))
  have hu := mul_le_mul_of_nonneg_left (le_trans ha (le_mul_of_one_le_left
    (JointMass.cost_nonneg h.near hf hw) (le_add_of_nonneg_right hz.1)))
    (mul_nonneg hq.le hr.le)
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hq hr) hg)
  linarith only [hu,hi,he]

omit h in
theorem length_at_peak (hp : Recur.Peak d w G) (h : Region d (G 0) w) :
    gap d ≤ 3*(1-(G 0).z sLow) := by
  have hz := h.valid.level low_band
  have hi := ShortCrossing.average_limit hp.near hp.speed hp.occurs 0
    (left_mem_Ico.mpr hz.2)
  rw [JointMass.average,div_le_iff₀ (sub_pos.mpr hz.2)] at hi
  have ht : ShortCrossing.limit d ≤ 3 := by
    rw [ShortCrossing.limit]
    linarith only [h.gap_bound]
  linarith only [hi,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hz.2.le),
    JointMass.tail_crossing h.valid,mul_nonneg (JointMass.tariff_pos h.valid).le
      (sq_nonneg (1-(G 0).z sLow))]

end LongRange

end PeriodicFronts
