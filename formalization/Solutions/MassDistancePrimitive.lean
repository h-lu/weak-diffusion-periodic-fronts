module
public import Solutions.MassDistanceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Closed primitives for cubic functions of one minus the square
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def polynomial (a b c k x : ℝ) := a+b*B x+c*B x^2+k*B x^3

def primitive (a b c k x : ℝ) :=
  (a+b+c+k)*x - (b+2*c+3*k)/3*x^3 + (c+3*k)/5*x^5 - k/7*x^7

theorem primitive_rate (a b c k x : ℝ) :
    HasDerivAt (primitive a b c k) (polynomial a b c k x) x := by
  have h := hasDerivAt_id' x
  refine ((((h.const_mul (a+b+c+k)).sub ((h.fun_pow 3).const_mul ((b+2*c+3*k)/3))).add
    ((h.fun_pow 5).const_mul ((c+3*k)/5))).sub ((h.fun_pow 7).const_mul (k/7))).congr_deriv ?_
  simp only [polynomial,B]
  ring

theorem polynomial_cont (a b c k : ℝ) : Continuous (polynomial a b c k) :=
  ((continuous_const.add (continuous_const.mul B_cont)).add
    (continuous_const.mul (B_cont.pow 2))).add (continuous_const.mul (B_cont.pow 3))

theorem polynomial_int (a b c k x y : ℝ) : IntegrableOn (polynomial a b c k) (Ico x y) :=
  ((polynomial_cont a b c k).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem polynomial_total (hxy : x ≤ y) (a b c k : ℝ) :
    (∫ t in Ico x y, polynomial a b c k t) =
      primitive a b c k y - primitive a b c k x := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (fun _ _ => (primitive_rate _ _ _ _ _).continuousAt.continuousWithinAt)
    (fun _ _ => primitive_rate _ _ _ _ _) ((polynomial_cont _ _ _ _).intervalIntegrable _ _)

def below (s : ℝ) :=
  primitive (19/40*s) (-(441/5000)*s^2) (67/10000*s^3) (-(9/50000)*s^4)

def above (s : ℝ) :=
  primitive (3/5*s) (-(137/1000)*s^2) (3/250*s^3) 0

theorem below_zero (s : ℝ) : below s 0 = 0 := by simp [below,primitive]
theorem above_zero (s : ℝ) : above s 0 = 0 := by simp [above,primitive]

theorem below_eq (s t : ℝ) :
    polynomial (19/40*s) (-(441/5000)*s^2) (67/10000*s^3) (-(9/50000)*s^4) t =
      s*lower (s*B t) := by
  rw [polynomial,lower]
  ring

theorem above_eq (s t : ℝ) :
    polynomial (3/5*s) (-(137/1000)*s^2) (3/250*s^3) 0 t = s*upper (s*B t) := by
  rw [polynomial,upper]
  ring

end MassDistance

end PeriodicFronts
