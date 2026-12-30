module
public import Solutions.BackIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative sign for an algebraic upper bound on the arctangent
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

def root (x : ℝ) := √(1+2/5*x^2)
def diff (x : ℝ) := x/root x - arctan x
def signTest (x : ℝ) := 100/x^2 + 65 - 8*x^2

theorem root_pos (x : ℝ) : 0 < root x := by unfold root; positivity
theorem root_sq (x : ℝ) : root x^2 = 1+2/5*x^2 := sq_sqrt (by positivity)

theorem test_anti (hx : 0 < x) (h : x ≤ y) : signTest y ≤ signTest x := by
  have hi := pow_le_pow_left₀ hx.le h 2
  exact sub_le_sub (add_le_add (div_le_div_of_nonneg_left (by norm_num) (pow_pos hx 2) hi)
    le_rfl) (mul_le_mul_of_nonneg_left hi (by norm_num))

theorem diff_deriv (x : ℝ) : HasDerivAt diff (1/root x^3 - 1/(1+x^2)) x := by
  have hi := root_pos x
  have hh : HasDerivAt root (2/5*(2*x)/(2*root x)) x := by
    refine (((((hasDerivAt_id' x).pow 2).const_mul (2/5)).const_add 1).sqrt
      (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
    simp only [root, Nat.cast_ofNat, Pi.pow_apply]
    ring
  refine HasDerivAt.sub ?_ (Real.hasDerivAt_arctan x)
  refine ((hasDerivAt_id' x).div hh hi.ne').congr_deriv ?_
  field_simp
  linarith only [root_sq x]

theorem test_formula (hx : 0 < x) :
    (1+x^2)^2 - (root x^3)^2 = x^4/125 * signTest x := by
  rw [← pow_mul,show (3:ℕ)*2 = 2*3 from rfl,pow_mul,root_sq,signTest]
  field_simp
  ring

theorem deriv_positive (hx : 0 < x) (ht : 0 ≤ signTest x) : 0 ≤ deriv diff x := by
  have hi := pow_pos (root_pos x) 3
  rw [(diff_deriv x).deriv,sub_nonneg]
  apply one_div_le_one_div_of_le hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [← sub_nonneg,test_formula hx]
  exact mul_nonneg (by positivity) ht

theorem deriv_negative (hx : 0 < x) (ht : signTest x ≤ 0) : deriv diff x ≤ 0 := by
  have hi := pow_pos (root_pos x) 3
  rw [(diff_deriv x).deriv,sub_nonpos]
  apply one_div_le_one_div_of_le (by positivity)
  apply le_of_sq_le_sq _ hi.le
  rw [← sub_nonpos,test_formula hx]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ht

end BackDecay

end PeriodicFronts
