module
public import Solutions.UpperRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The reciprocal deficit bounded by a linear and a quadratic term
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def cost (C b p t : ℝ) := |t| + gamma C b p*t^2

def change (b p l t : ℝ) :=
  2*√(p+b)*(√(l+b)-√(t+b))

theorem step_expand (hb : 0 ≤ b) (hp : 0 < p) (ht : 0 < t) :
    p^2 * (1/t - 1/p) =
      step b p t + ((√(p+b)+√(t+b))^2 - t) * (√(p+b)-√(t+b))^2 / t := by
  have he : p^2*(1/t-1/p) = p-t + (p-t)^2/t := by field_simp; ring
  have hl := shifted_terms hb hp ht
  dsimp only at hl
  rw [he,hl.1,mul_pow]
  have hv : (√(p+b)-√(t+b))*(√(p+b)+√(t+b)) =
      step b p t - (√(p+b)-√(t+b))^2 := hl.1.symm.trans hl.2
  rw [hv]
  field_simp
  ring

theorem step_le (hC : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) (ht : 1/C ≤ t) :
    p^2 * (1/t - 1/p) ≤ step b p t + gamma C b p * step b p t ^ 2 := by
  have hh := (one_div_pos.mpr hC).trans_le ht
  rw [step_expand hb hp hh,add_le_add_iff_left,div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_right (step_coefficient hC hb hp ht) (sq_nonneg _)).trans_eq
    (by rw [step]; ring)

theorem change_cost_nonneg (hC : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) (t : ℝ) :
    0 ≤ cost C b p t :=
  add_nonneg (abs_nonneg _) (mul_nonneg (gamma_pos hC hb hp).le (sq_nonneg _))

theorem reciprocal (hC : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) (ht : 1/C ≤ t)
    (htp : t ≤ p) (hpl : p ≤ l) :
    p^2 * (1/t - 1/p) ≤ cost C b p (change b p l t) := by
  have hu : step b p t ≤ change b p l t :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (sqrt_le_sqrt (add_le_add_left hpl b)) _)
      (mul_nonneg two_pos.le (sqrt_nonneg _))
  refine (step_le hC hb hp ht).trans ?_
  exact add_le_add (hu.trans (le_abs_self _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (step_order hb hp htp) hu 2)
      (gamma_pos hC hb hp).le)

end UpperPrice

end PeriodicFronts
