module
public import Solutions.ProbeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform motion on a time strip with fixed terminal parameter
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

variable {A : ℝ → ℝ}

def motion (ε ν : ℝ) (A : ℝ → ℝ) (a r t : ℝ) :=
  r + ∫ u in a..t, speed ε ν A u

def excursion (ε ν M T : ℝ) := (3/2*ε*ν^2 + ν*M)*T

theorem speed_cont (h : Continuous A) (ε ν : ℝ) : Continuous (speed ε ν A) :=
  continuous_const.add (continuous_const.mul (continuous_const.mul h))

theorem motion_end (ε ν : ℝ) (A : ℝ → ℝ) (a r : ℝ) :
    motion ε ν A a r a = r := by
  simp [motion]

theorem motion_dt (h : Continuous A) (ε ν a r t : ℝ) :
    HasDerivAt (motion ε ν A a r) (speed ε ν A t) t := by
  have hc := speed_cont h ε ν
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add r

theorem motion_bound (h : Continuous A) (hε : 0 < ε) (hν : 0 < ν)
    (hm : 0 < M) (hf : ∀ t, |F (A t)| ≤ M) (ha : a ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (r : ℝ) :
    r - excursion ε ν M T ≤ motion ε ν A a r t := by
  have hb : ∀ u, |speed ε ν A u| ≤ 3/2*ε*ν^2+ν*M := by
    intro u
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (show 0 < 3/2*ε*ν^2 by positivity),abs_mul,abs_of_pos hν]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf u) hν.le)
  have hs := slope_bound (motion_dt h ε ν a r) hb a t
  rw [motion_end] at hs
  have hx : |t-a| ≤ T := abs_le.mpr ⟨by linarith [ht.1,ha.2],by linarith [ht.2,ha.1]⟩
  have he : |motion ε ν A a r t - r| ≤ excursion ε ν M T :=
    hs.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  linarith only [(abs_le.mp he).1]

end Attract

end PeriodicFronts
