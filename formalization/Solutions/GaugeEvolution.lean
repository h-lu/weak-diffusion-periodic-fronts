module
public import Solutions.GaugeSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact inhomogeneous equation after a change of time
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}


namespace Mode

theorem Regular.first (hp : P.Regular) (hj : J.Regular) (f : ℝ → ℝ) (t : ℝ)
    (hx : x ∈ openLevels) :
    deriv ((P.change J f).G t) x = deriv (P.G t) x + f t * deriv (J.G t) x :=
  ((Mix.diff (hp.space t) hx).fun_add ((Mix.diff (hj.space t) hx).const_mul (f t))).deriv

theorem Regular.shifted_speed (hp : P.Regular) (hj : J.Regular)
    (ε : ℝ) (Q : Positions) (f : ℝ → ℝ) (hz : Z t ∈ openLevels) :
    (P.change J f).speed ε Q Z t = P.speed ε Q Z t + f t*J.speed ε Q Z t := by
  unfold speed
  rw [hp.first hj f t hz,hp.second hj f t hz]
  simp only [change]
  ring

namespace Equation
variable (hp : P.Equation ε η s E Q Z) (hj : J.Equation ε η s E Q Z)
  (hf : HasDerivWithinAt f v (Iic t) t)
include hp hj hf

theorem field_left (ht : t ≤ s) :
    let M := P.change J f
    HasDerivWithinAt M.e
      (beta/η*(deriv PeriodicFronts.R (E t)*M.e t - M.read Z t)+v*J.e t) (Iic t) t := by
  refine ((hp.voltage ht).hasDerivWithinAt.fun_add
    (hf.fun_mul (hj.voltage ht).hasDerivWithinAt)).congr_deriv ?_
  simp only [read,change]
  ring

theorem read_left (hz : Z t ∈ openLevels) (hd : DifferentiableAt ℝ Z t) :
    HasDerivWithinAt ((P.change J f).read Z)
      ((P.change J f).speed ε Q Z t + v*J.read Z t) (Iic t) t := by
  rw [hp.shifted_speed hj.toRegular ε Q f hz]
  refine ((hp.read_rate hz hd).hasDerivWithinAt.fun_add
    (hf.fun_mul (hj.read_rate hz hd).hasDerivWithinAt)).congr_deriv ?_
  ring

theorem mass_left (hx : x ∈ openLevels) :
    let M := P.change J f
    HasDerivWithinAt (fun u => M.G u x)
      (ε * inverseSlope Q t x ^ 2 * deriv (deriv (M.G t)) x + 7*M.e t * B x +
        v*J.G t x) (Iic t) t := by
  refine ((hp.primitive t hx).hasDerivWithinAt.fun_add
    (hf.fun_mul (hj.primitive t hx).hasDerivWithinAt)).congr_deriv ?_
  rw [hp.second hj.toRegular f t hx]
  simp only [change]
  ring

end Equation
end Mode


end PastFlow

end Attract

end PeriodicFronts
