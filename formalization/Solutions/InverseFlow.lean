module
public import Solutions.InverseMass
import Mathlib.Tactic.Ring

/-!
# Inverse coordinates of the actual complete trajectory
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)}

theorem FullProfile.inverseFlow (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) : InverseFlow ε Y (quantile d n) (crossLevel d n) := by
  refine ⟨h.quantile_smooth,h.cross_cont,fun t => ?_⟩
  have hr : HasDerivAt (shift (quantile d n))
      (F (electric Y t) + 2*ε*inverseSlope (quantile d n) t 0) t := by
    rw [h.shift_eq]
    exact h.centre_rate hc hε hη t
  refine ⟨h.inverse_at t,h.slope_mono t,h.cross_mem t,h.quantile_level t |d|,
    (h.weighted_slope_integral t zero_level).1,h.shift_integral t,h.observe_eq t,hr,
    h.sensor_rate hc hε hη t,?_⟩
  intro y hy
  have hy' := levels_open hy
  exact ⟨h.quantile_odd t hy',h.slope_pos t hy',h.position_time t hy',
    ((h.slope_time t hy').fun_sub hr).congr_deriv (by ring)⟩

theorem Plan.CompleteIn.inverse (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Q z, InverseFlow ε Y Q z := by
  obtain ⟨n,hn⟩ := h.fullProfile hε hη
  exact ⟨_,_,hn.inverseFlow h.1 hε hη⟩

theorem inverse_goal : InverseGoal := fun _ _ _ hε hη _ _ h => h.inverse hε hη

end PeriodicFronts
