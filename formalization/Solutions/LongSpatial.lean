module
public import Solutions.LongFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure floor and resulting cost for a realized candidate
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


theorem Region.center_scale (hx : distance (f.z sLow) = T^4) :
    scale T ≤ center d f w*Sweep.reach f := by
  rw [scale,← hx]
  exact h.scaled h.center_floor

theorem Region.project_scale (hx : distance (f.z sLow) = T^4) :
    scale T ≤ TrialFlow.project d f w*Sweep.reach f := by
  rw [scale,← hx]
  exact h.scaled h.project_floor

theorem Region.project_large : 90 ≤ TrialFlow.project d f w := by
  linarith only [h.project_floor,h.long]

theorem Region.first (hu : 8/3 ≤ T) (hx : distance (f.z sLow) = T^4) :
    |(TrialFlow.trial d f w).first| ≤ 481/1000 * (TrialFlow.trial d f w).Ni^2 :=
  LongRange.first h.near h.valid h.speed h.regular hu hx (h.project_scale hx)

theorem Region.third (hu : 8/3 ≤ T) (hx : distance (f.z sLow) = T^4) :
    |(TrialFlow.trial d f w).third| ≤
      |TrialFlow.project d f w - center d f w| * (51/1000 * (TrialFlow.trial d f w).Ni) :=
  LongRange.third h.near h.valid h.speed h.regular hu hx (h.project_scale hx) (h.center_scale hx)

theorem Region.project_upper (hp : center d f w < TrialFlow.project d f w) :
    TrialFlow.project d f w ≤ 5/2*distance (f.z sLow) := by
  have hq := project_pos h.valid h.speed
  have hv := h.mass.trans (order_above h.near h.valid h.speed hp).2
  linarith only [(content_window h.valid h.speed hq (h.valid.level low_band)).1,
    mul_le_mul_of_nonneg_left hv hq.le,h.dist_pos]

theorem Region.center_short (hp : center d f w < TrialFlow.project d f w) :
    1-pivot d f w ≤ 2*center d f w*gap d := by
  apply pivot_short h.near h.valid h.speed
  have hu := mul_le_mul_of_nonneg_right (hp.le.trans (h.project_upper hp))
    (cap_spec h.near).1.1.le
  linarith only [hu,h.cap]

end LongRange

end PeriodicFronts
