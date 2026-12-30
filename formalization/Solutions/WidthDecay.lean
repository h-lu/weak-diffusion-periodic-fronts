module
public import Solutions.ShellBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two attenuation inequalities for the two orders of the moving length
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def Shrink (c s : ℝ) := ∀ x ∈ Icc (0:ℝ) 1, (1-x)*(exp (-(c/2*x))+s*x)^2 ≤ 1
def Stretch (c s : ℝ) := ∀ x ∈ Icc (0:ℝ) 1, exp (-(c/2*x))+s*x ≤ 1

theorem exp_quad (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  have he := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos x)]
  have ha : 0 ≤ 1-x+x^2/2 := by linarith only [sq_nonneg (x-1)]
  linarith only [mul_le_mul_of_nonneg_left he ha,pow_nonneg hx 4]

theorem root_poly (hx : 0 ≤ x) :
    (1-x)*(1+x/2+3/8*x^2+5/16*x^3)^2 ≤ 1 := by
  linarith only [pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7]

theorem shrink (hu : 0 ≤ u) (hc : u ≤ c/2) (hs : 0 ≤ s)
    (ha : s + 5/16*v^2 ≤ 1/2+u) (hb : u^2/2 ≤ 3/8+5/8*v) : Shrink c s := by
  intro x hx
  have hi := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc hx.1))
  have ht := hi.trans (exp_quad (mul_nonneg hu hx.1))
  have he : exp (-(c/2*x))+s*x ≤ 1+x/2+3/8*x^2+5/16*x^3 := by
    linarith only [ht,mul_le_mul_of_nonneg_right ha hx.1,
      mul_le_mul_of_nonneg_right hb (sq_nonneg x),mul_nonneg hx.1 (sq_nonneg (x-v))]
  have hl := add_nonneg (exp_pos (-(c/2*x))).le (mul_nonneg hs hx.1)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl he 2)
    (sub_nonneg.mpr hx.2)).trans (root_poly hx.1)

theorem stretch (hc : 0 ≤ c) (hs : 0 ≤ s) (he : s*(2+c) ≤ c) : Stretch c s := by
  intro x hx
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (c/2*x)) (exp_pos (-(c/2*x))).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hi
  apply le_of_mul_le_mul_left _ (show 0 < c/2*x+1 from
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hx.1) one_pos)
  linarith only [hi,mul_le_mul_of_nonneg_right he hx.1,mul_nonneg (mul_nonneg hs hc)
    (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]

end WidthBound

end PeriodicFronts
