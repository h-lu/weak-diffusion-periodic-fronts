module
public import Solutions.HighThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform pressure floors and signed jump constants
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

theorem Zone.project_floor : 4 ≤ TrialFlow.project d f w := by
  have hp := project_pos h.valid h.speed
  have he : Sweep.reach f ≤ 2 := by
    linarith only [Observation.reach_gap h.near h.valid,h.near.1]
  linarith only [h.project_scale (eight h.far),mul_le_mul_of_nonneg_left he hp.le]

theorem Zone.below_scale (hp : TrialFlow.project d f w < center d f w) :
    19/10*distance (f.z sLow) ≤ TrialFlow.project d f w*Sweep.reach f :=
  h.lower_scale hp (by linarith only [h.far]) (below_line h.far)

theorem Zone.low_jump (hp : TrialFlow.project d f w ≤ center d f w) :
    |TrialFlow.project d f w - center d f w| ≤ 27/100*(TrialFlow.trial d f w).No := by
  rcases hp.eq_or_lt with he|he
  · rw [he,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (CutCost.No_nonneg _ _ _)
  exact h.below he

omit h in
theorem jump (hs : Recur.Peak d w G) (hx : 6 ≤ distance ((G 0).z sLow)) :
    |TrialFlow.project d (G 0) w - center d (G 0) w| ≤
      9/5*(TrialFlow.trial d (G 0) w).No := by
  have hh := of_peak hs hx
  rcases le_or_gt (TrialFlow.project d (G 0) w) (center d (G 0) w) with hp|hp
  · exact (hh.low_jump hp).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (CutCost.No_nonneg _ _ _))
  exact above hs hh hp hh.project_floor

end HighZone

end PeriodicFronts
