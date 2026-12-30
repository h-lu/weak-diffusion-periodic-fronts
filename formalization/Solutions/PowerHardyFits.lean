module
public import Solutions.PowerHardyPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar polynomial test for the weighted exterior inequality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def poly (τ m a b x : ℝ) :=
  2*m*(1-a)+τ*m^2 + (a-a^2-3*b*m+2*m*a*τ)*x +
    (b-3*a*b+τ*(a^2+3*b*m))*x^2 + (3*a*b*τ-9*b^2/4)*x^3 + 9*τ*b^2*x^4/4

structure Fits (l τ m a b k : ℝ) : Prop where
  base : 1 ≤ l
  rate : τ ∈ Icc (0:ℝ) 1
  start : 0 ≤ m
  steep : τ*m ≤ 2
  gain : 0 ≤ k
  test : ∀ x ∈ Icc (0:ℝ) 1, k ≤ (l-(l-1)*x)*poly τ m a b x

theorem poly_eq (hx : 0 ≤ x) :
    potential m a b x - (1-τ*x)*tangent m a b x^2 = x*poly τ m a b x := by
  rw [right_value hx,right_tangent hx,poly]
  ring

theorem negative_bound (hm : 0 ≤ m) (ht : τ*m ≤ 2) (hx : x ≤ 0) :
    (1-τ*x)*tangent m a b x^2 ≤ potential m a b x := by
  simp only [potential,tangent,ite_eq_left hx]
  rcases hm.eq_or_lt with hm|hm
  · simp [← hm]
  have he : 1-τ*x ≤ exp (-(2*x/m)) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [← neg_div,← sub_le_iff_le_add,le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonpos_right ht hx]
  rw [mul_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
  calc
    _ ≤ exp (-(2*x/m))*exp (2*x/m)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = exp (2*x/m) := by rw [sq,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem initial (hm : 0 ≤ m) (hx : x ≤ 0) :
    potential m a b x ≤ m^2 := by
  rw [potential,ite_eq_left hx]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos two_pos.le hx) hm))

theorem scalar (h : Fits l τ m a b k) (hx : x ≤ 1) :
    k * max x 0 ≤ (l-(l-1)*x)*(potential m a b x-(1-τ*x)*tangent m a b x^2) := by
  rcases le_total x 0 with ht|ht
  · rw [max_eq_right ht,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.base) ht).trans
        (zero_le_one.trans h.base))) (sub_nonneg.mpr (negative_bound h.start h.steep ht))
  rw [max_eq_left ht,poly_eq ht,mul_left_comm,mul_comm k]
  exact mul_le_mul_of_nonneg_left (h.test _ ⟨ht,hx⟩) ht

end PowerHardy

end PeriodicFronts
