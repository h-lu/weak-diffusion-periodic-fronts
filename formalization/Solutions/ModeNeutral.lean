module
public import Solutions.ModeHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The pressure law and second spatial derivative of the neutral mode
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


theorem pressure_time (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun u => inverseSlope (quantile d n) u y)
      (-(inverseSlope (quantile d n) t y ^ 2) *
       (F (electric Φ t) - ε*deriv (deriv (inverseSlope (quantile d n) t)) y)) t := by
  refine ((hasDerivAt_const t (1:ℝ)).fun_div (hn.slope_time t hy) (hn.slope_pos t hy).ne').congr_deriv ?_
  unfold inverseSlope
  rw [div_pow]
  ring

theorem tangent_dx (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt ((tangent ε (electric Φ) (quantile d n)).G t)
      (-2*y * F (electric Φ t) + 2*ε*deriv (inverseSlope (quantile d n) t) y) y :=
  ((B_deriv y).mul_const _).fun_add
    (((hn.pressure_smooth t hy).differentiableAt (by simp)).hasDerivAt.const_mul _)

theorem tangent_dxx (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (deriv ((tangent ε (electric Φ) (quantile d n)).G t))
      (-2 * F (electric Φ t) + 2*ε*deriv (deriv (inverseSlope (quantile d n) t)) y) y := by
  have hd := ((smooth_derivAt (hn.pressure_smooth t hy)).differentiableAt (by simp)).hasDerivAt
  refine (((((hasDerivAt_id' y).const_mul (-2)).mul_const (F (electric Φ t))).fun_add
    (hd.const_mul (2*ε))).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
  exact (tangent_dx hn t hx).deriv

theorem tangent_primitive (hn : FullProfile ε Φ n) (hc : RegularPeriodic ε η Φ)
    (t : ℝ) (hy : y ∈ openLevels) :
    let J := tangent ε (electric Φ) (quantile d n)
    HasDerivAt (fun u => J.G u y)
      (ε*inverseSlope (quantile d n) t y ^ 2 * deriv (deriv (J.G t)) y + 7*J.e t*B y) t := by
  have he := (hc.1.2.2.1 t (mem_univ _)).differentiableAt.hasDerivAt
  refine (((he.const_mul 7).const_mul (B y)).fun_add
    ((pressure_time hn t hy).const_mul (2*ε))).congr_deriv ?_
  rw [(tangent_dxx hn t hy).deriv]
  simp only [tangent]
  ring


end PastFlow

end Attract

end PeriodicFronts
