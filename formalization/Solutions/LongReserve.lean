module
public import Solutions.LongSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Width and joint charge estimates for large pressures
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


theorem Region.cap_square : capLength d ^ 2 ≤ 23/10*gap d := by
  have he : scaledMass d*capLength d^2 = gap d*(1-capLength d) := (cap_spec h.near).2
  linarith only [he,mul_le_mul_of_nonneg_right h.mass (sq_nonneg (capLength d)),
    mul_pos h.near.1 (cap_spec h.near).1.1,h.near.1]

theorem Region.reserve : UpperPrice.reserve d f ≤ 33/10*gap d := by
  rw [UpperPrice.reserve]
  linarith only [h.cap_square,mul_le_mul_of_nonneg_right h.tariff (sq_nonneg (capLength d))]

theorem Region.base : gap d ≤ UpperPrice.reserve d f :=
  le_add_of_nonneg_right (mul_nonneg (JointMass.tariff_pos h.valid).le (sq_nonneg _))

theorem Region.center_width (hp : center d f w < TrialFlow.project d f w) :
    1-f.z sLow ≤ 2*TrialFlow.project d f w*gap d := by
  linarith only [(order_above h.near h.valid h.speed hp).1,h.center_short hp,
    mul_le_mul_of_nonneg_right hp.le h.near.1.le]

theorem Region.lower_width (hp : TrialFlow.project d f w < center d f w) :
    1-f.z sLow ≤ 64*TrialFlow.project d f w*gap d := by
  have hq := project_pos h.valid h.speed
  rcases le_or_gt (TrialFlow.project d f w*capLength d) (1/16) with hh|hh
  · linarith only [short_below h.near h.valid h.speed hp hh,mul_pos hq h.near.1]
  have hu := mul_le_mul_of_nonneg_right hh.le (cap_spec h.near).1.1.le
  linarith only [hu,cap_exterior h.near h.valid,mul_le_mul_of_nonneg_left
    (EndGap.cap_sq h.near h.small) hq.le]

theorem Region.charge :
    gap d * |TrialFlow.project d f w-center d f w| ≤ JointMass.cost d f w := by
  have hh := JointMass.radius_pos h.near h.valid h.speed
  have ht := JointMass.mismatch_nonneg h.near h.valid h.speed
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg two_pos.le hh.le) (scaled_pos h.near).le)) (abs_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg two_pos.le hh.le) ht))

end LongRange

end PeriodicFronts
