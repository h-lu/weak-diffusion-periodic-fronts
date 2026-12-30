module
public import Solutions.ProbeSkew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact nonlinear transport coefficient and the cost of changing field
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

def velocity (E u v : ℝ) := -F E * (1-u-v)
def slopeSpeed (ε ν E : ℝ) := 3/2*ε*ν^2 + ν*F E

theorem velocity_delta (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hb : |F b| ≤ M) :
    |velocity a u v + F b*(1-2*v)| ≤ 7*|a-b| + M*|u-v| := by
  have hn : |1-u-v| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hu.2,hv.2],by linarith only [hu.1,hv.1]⟩
  rw [show velocity a u v + F b*(1-2*v) = -(7*(a-b))*(1-u-v)+F b*(u-v)
    by unfold velocity F; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7),
    abs_mul (F b)]
  exact add_le_add (mul_le_of_le_one_right (by positivity) hn)
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem velocity_cost (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hb : |F b| ≤ M) (hz : |z| ≤ 1) (he : |(1-2*v)*z+1| ≤ H) :
    velocity a u v*z-F b ≤ 7*|a-b| + M*|u-v| + M*H := by
  have hd := velocity_delta (a := a) hu hv hb
  have h₁ := Mix.abs_unit_mul hz hd
  have h₂ : |F b*((1-2*v)*z+1)| ≤ M*H := by
    rw [abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) ((abs_nonneg _).trans hb)
  linarith only [(le_abs_self _).trans h₁,(neg_le_abs _).trans h₂]

theorem velocity_balance (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hb : |F b| ≤ M) (hz : |z| ≤ 1) (he : |(1-2*v)*z+1| ≤ H)
    (hc : 7*|a-b| + M*|u-v| ≤ ε*ν/2) (hν : 0 < ν) :
    ε*ν^2 + velocity a u v*(ν*z) - slopeSpeed ε ν b ≤ ν*(M*H) := by
  unfold slopeSpeed
  linarith only [mul_le_mul_of_nonneg_left (velocity_cost (a := a) hu hv hb hz he) hν.le,
    mul_le_mul_of_nonneg_left hc hν.le]

end Attract

end PeriodicFronts
