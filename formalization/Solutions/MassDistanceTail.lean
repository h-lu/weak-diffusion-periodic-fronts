module
public import Solutions.MassDistanceTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Closed primitives for the exterior velocity deficit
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

def base (x : ℝ) := -2 * log (1-x/2)

def weighted (a b c k x : ℝ) :=
  a*x^2 + 4*b/3*x^3 + (2*c-b/2)*x^4 + (16*k/5-8*c/5)*x^5 +
    (c/3-4*k)*x^6 + 12*k/7*x^7 - k/4*x^8

def tail (a b c k x : ℝ) := base x - weighted a b c k x

def tailBelow (s : ℝ) := tail (3/5*s) (-(137/1000)*s^2) (3/250*s^3) 0

def tailAbove (s : ℝ) :=
  tail (19/40*s) (-(441/5000)*s^2) (67/10000*s^3) (-(9/50000)*s^4)

theorem tail_zero (a b c k : ℝ) : tail a b c k 0 = 0 := by
  simp [tail,base,weighted]

theorem base_rate (hx : x ∈ strip) : HasDerivAt base (2/(2-x)) x := by
  have ht : 0 < 1-x/2 := by linarith only [hx.2]
  have hs := sub_pos.mpr hx.2
  refine (((((hasDerivAt_id' x).div_const 2).const_sub 1).log ht.ne').const_mul (-2)).congr_deriv ?_
  field_simp

theorem weighted_rate (a b c k x : ℝ) :
    HasDerivAt (weighted a b c k) (2*x*polynomial a b c k (1-x)) x := by
  have h := hasDerivAt_id' x
  have h₂ := (h.fun_pow 2).const_mul a
  have h₃ := (h.fun_pow 3).const_mul (4*b/3)
  have h₄ := (h.fun_pow 4).const_mul (2*c-b/2)
  have h₅ := (h.fun_pow 5).const_mul (16*k/5-8*c/5)
  have h₆ := (h.fun_pow 6).const_mul (c/3-4*k)
  have h₇ := (h.fun_pow 7).const_mul (12*k/7)
  have h₈ := (h.fun_pow 8).const_mul (k/4)
  refine ((((((h₂.add h₃).add h₄).add h₅).add h₆).add h₇).sub h₈).congr_deriv ?_
  simp only [polynomial,B]
  ring

theorem tail_rate (hx : x ∈ strip) (a b c k : ℝ) :
    HasDerivAt (tail a b c k) (2/(2-x)-2*x*polynomial a b c k (1-x)) x :=
  (base_rate hx).sub (weighted_rate a b c k x)

theorem tail_cont (a b c k : ℝ) : ContinuousOn (tail a b c k) strip :=
  fun _ hx => (tail_rate hx _ _ _ _).continuousAt.continuousWithinAt

end MassDistance

end PeriodicFronts
