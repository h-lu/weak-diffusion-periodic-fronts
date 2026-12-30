module
public import Solutions.ShellUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic exponential majorant for the difference quotient of the exponential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def scale (x : ℝ) := x/2 + x^2/24

theorem scale_deriv (x : ℝ) : HasDerivAt scale (1/2+x/12) x := by
  refine (((hasDerivAt_id' x).div_const 2).fun_add
    (((hasDerivAt_id' x).pow 2).div_const 24)).congr_deriv ?_
  norm_num
  ring

theorem scale_poly (hx : 0 ≤ x) :
    exp x ≤ (1+x/2+x^2/12) * exp (scale x) := by
  let F := fun t => (1+t/2+t^2/12) * exp (scale t - t)
  have hd (t : ℝ) : HasDerivAt F (t^3/144 * exp (scale t - t)) t := by
    have he := (((hasDerivAt_id' t).div_const 2).const_add 1).fun_add
      (((hasDerivAt_id' t).pow 2).div_const 12)
    refine (he.mul ((scale_deriv t).sub (hasDerivAt_id' t)).exp).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    positivity
  have he := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  have hz : F 0 = 1 := by norm_num [F,scale]
  rw [hz] at he
  change 1 ≤ _ * exp (scale x - x) at he
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos x),one_mul] at he
  exact he

theorem difference_quotient (hx : 0 ≤ x) : exp x - 1 ≤ x * exp (scale x) := by
  let F := fun t => t * exp (scale t) - exp t
  have hd (t : ℝ) : HasDerivAt F
      ((1+t/2+t^2/12)*exp (scale t) - exp t) t := by
    refine (((hasDerivAt_id' t).mul (scale_deriv t).exp).sub
      (Real.hasDerivAt_exp t)).congr_deriv ?_
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (scale_poly (interior_subset ht))
  have he := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  have hz : F 0 = -1 := by norm_num [F]
  rw [hz] at he
  unfold F at he
  linarith only [he]

end ShellBound

end PeriodicFronts
