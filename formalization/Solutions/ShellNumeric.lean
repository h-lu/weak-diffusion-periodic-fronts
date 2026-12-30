module
public import Solutions.ShellLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational test for the exponential coefficient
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

def trunc (x : ℝ) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120

theorem trunc_le (hx : 0 ≤ x) : trunc x * exp x ≤ 1 := by
  let F := fun t => trunc t * exp t
  have hd (t : ℝ) : HasDerivAt F (-(t^5/120)*exp t) t := by
    have hi := hasDerivAt_id' t
    have hr := ((((hi.const_sub 1).fun_add ((hi.pow 2).div_const 2)).fun_sub
      ((hi.pow 3).div_const 6)).fun_add ((hi.pow 4).div_const 24)).fun_sub
      ((hi.pow 5).div_const 120)
    refine (hr.mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    norm_num
    ring
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  have he := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  rwa [show F 0 = 1 by norm_num [F,trunc]] at he

theorem trunc_test (hx : 0 ≤ x) (ht : 0 ≤ trunc (x/4))
    (hm : factor*m ≤ trunc (x/4)^4) :
    factor*m*exp x ≤ 1 := by
  have hi := pow_le_pow_left₀ (mul_nonneg ht (exp_pos _).le)
    (trunc_le (div_nonneg hx (by norm_num))) 4
  have he : exp (x/4)^4 = exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [mul_pow,he,one_pow] at hi
  exact (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans hi

end ShellBound

end PeriodicFronts
