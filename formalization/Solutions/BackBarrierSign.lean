module
public import Solutions.BackBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform real arctangent bound for the cumulative mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem diff_large (hx : 20 ≤ x) : 0 ≤ diff x := by
  have hi : 0 < x := by linarith only [hx]
  rw [diff,sub_nonneg,le_div_iff₀ (root_pos x)]
  refine le_trans (mul_le_mul_of_nonneg_right (show arctan x ≤ 315/200 by
    linarith only [arctan_lt_pi_div_two x,pi_lt_d2]) (root_pos x).le) ?_
  apply le_of_sq_le_sq _ hi.le
  rw [mul_pow,root_sq]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hx 2]

theorem arctan_le (hx : 0 ≤ x) : arctan x ≤ x/root x := by
  rw [← sub_nonneg]
  change 0 ≤ diff x
  have hz : diff 0 = 0 := by simp [diff]
  rcases hx.eq_or_lt with h|h
  · exact h ▸ hz.ge
  rcases le_total 0 (signTest x) with hi|hi
  · have hm : MonotoneOn diff (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (diff_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (diff_deriv t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      exact deriv_positive ht.1 (hi.trans (test_anti ht.1 ht.2.le))
    exact hz.ge.trans (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)
  have hm : AntitoneOn diff (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (diff_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (diff_deriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he : x ≤ t := interior_subset ht
    exact deriv_negative (h.trans_le he) ((test_anti h he).trans hi)
  exact (diff_large (le_max_right x 20)).trans (hm self_mem_Ici (le_max_left _ _) (le_max_left _ _))

theorem arctan_square (hx : 0 ≤ x) : arctan x ^ 2 * (1+2/5*x^2) ≤ x^2 := by
  have hh := (le_div_iff₀ (root_pos x)).mp (arctan_le hx)
  rw [← root_sq,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (arctan_nonneg.mpr hx) (root_pos x).le) hh 2

end BackDecay

end PeriodicFronts
