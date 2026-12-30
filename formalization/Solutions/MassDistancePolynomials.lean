module
public import Solutions.MassDistanceExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial bounds for the normalized inverse velocity on the whole half-line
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

def lower (x : ℝ) := 19/40-441/5000*x+67/10000*x^2-9/50000*x^3

theorem lower_poly (hx : 0 ≤ x) :
    1 ≤ (1-x*lower x)*ShellBound.poly x^2 := by
  rw [ShellBound.poly,lower]
  have hi := sq_nonneg (x*(x-12/5))
  have hj := sq_nonneg (x*(x-12/5)*(x-53/4))
  linarith only [sq_nonneg x,pow_nonneg hx 3,hi,mul_nonneg hx hi,hj,mul_nonneg hx hj,
    mul_nonneg (sq_nonneg x) hj,mul_nonneg (pow_nonneg hx 3) hj,
    mul_nonneg (pow_nonneg hx 4) hj]

theorem upper_poly (hx : 3/5 ≤ x) :
    ShellBound.factor * exp (ShellBound.scale (ShellBound.factor*x)) * residual x ≤ 1 := by
  let F := fun t => residual t * exp (ShellBound.scale (ShellBound.factor*t))
  have hd (t : ℝ) : HasDerivAt F ((change t + residual t *
      ((1/2+ShellBound.factor*t/12)*ShellBound.factor)) *
      exp (ShellBound.scale (ShellBound.factor*t))) t := by
    have he := (ShellBound.scale_deriv (ShellBound.factor*t)).comp t
      ((hasDerivAt_id' t).const_mul ShellBound.factor)
    refine ((residual_rate t).mul he.exp).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (residual_ineq (interior_subset ht)) (exp_pos _).le
  have h₁ : (0:ℝ) ≤ 3/5 := by norm_num
  have he := mul_le_mul_of_nonneg_left (hm h₁ (h₁.trans hx) hx) ShellBound.factor_pos.le
  have hf := at_switch
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hf
  dsimp only [F] at he
  linarith only [he,hf]

theorem residual_le (hx : 0 < x) : 1-x*upper x ≤ Sweep.productLo x := by
  rcases le_total x (3/5) with hh|hh
  · exact le_trans (sub_le_sub_left (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (short_upper ⟨hx.le,hh⟩) hx.le) _) (le_max_left _ _)
  exact le_of_mul_le_mul_left ((upper_poly hh).trans (ShellBound.product_lo hx))
    (mul_pos ShellBound.factor_pos (exp_pos _))

end MassDistance

end PeriodicFronts
