module
public import Solutions.MassDistanceJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic upper envelope for the velocity deficit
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

def upper (x : ℝ) := 3/5-137/1000*x+3/250*x^2

def residual (x : ℝ) := 1-x*upper x

def change (x : ℝ) := -3/5+137/500*x-9/250*x^2

theorem exp_cubic (hx : 0 ≤ x) : 1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  let F := fun t => exp (-t) - (1-t+t^2/2-t^3/6)
  have hd (t : ℝ) : HasDerivAt F (1-t+t^2/2-exp (-t)) t := by
    have he := hasDerivAt_id' t
    refine (he.neg.exp.sub (((he.const_sub 1).add
      ((he.fun_pow 2).div_const 2)).sub ((he.fun_pow 3).div_const 6))).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (WidthBound.exp_quad (interior_subset ht))
  have h := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  rw [show F 0 = 0 by norm_num [F]] at h
  exact sub_nonneg.mp h

theorem short_upper (hx : x ∈ Icc (0:ℝ) (3/5)) : 52191/100000 ≤ upper x := by
  rw [upper]
  linarith only [hx.2,sq_nonneg (x-3/5)]

theorem residual_rate (x : ℝ) : HasDerivAt residual (change x) x := by
  have h := hasDerivAt_id' x
  have hu := ((h.const_mul (137/1000)).const_sub (3/5)).fun_add
    ((h.fun_pow 2).const_mul (3/250))
  refine ((h.mul hu).const_sub 1).congr_deriv ?_
  simp only [change]
  ring

theorem residual_ineq (hx : 0 ≤ x) :
    change x + residual x * ((1/2+ShellBound.factor*x/12)*ShellBound.factor) ≤ 0 := by
  rw [ShellBound.factor,change,residual,upper]
  linarith only [hx,sq_nonneg (x-11/4),sq_nonneg ((x-11/4)*(x-1/10)),
    sq_nonneg ((x-11/4)*x)]

theorem at_switch :
    ShellBound.factor * residual (3/5) ≤
      exp (-ShellBound.scale (ShellBound.factor*(3/5))) := by
  refine le_trans ?_ (exp_cubic (x := ShellBound.scale (ShellBound.factor*(3/5)))
    (by norm_num [ShellBound.scale,ShellBound.factor]))
  norm_num [ShellBound.scale,ShellBound.factor,residual,upper]

end MassDistance

end PeriodicFronts
