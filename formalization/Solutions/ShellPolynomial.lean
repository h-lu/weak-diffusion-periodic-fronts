module
public import Solutions.FixedComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An elementary majorant for the reciprocal square root of the trial product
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

def poly (x : ℝ) := 1 + 19/80*x + 27/625*x^2 + 1/200*x^3

theorem one_le_poly (hx : 0 ≤ x) : 1 ≤ poly x := by
  unfold poly
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3]

theorem poly_pos (hx : 0 ≤ x) : 0 < poly x := zero_lt_one.trans_le (one_le_poly hx)

theorem poly_mono (hx : 0 ≤ x) (h : x ≤ y) : poly x ≤ poly y := by
  unfold poly
  linarith only [h,pow_le_pow_left₀ hx h 2,pow_le_pow_left₀ hx h 3]

theorem polynomial_bound (hl : 0 ≤ l) :
    1 + (l + l^2/40) * poly (l + l^2/40)^2 ≤ exp l := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hl 15)
  norm_num [Finset.sum_range_succ,Nat.factorial,poly]
  linarith only [pow_nonneg hl 3,pow_nonneg hl 4,pow_nonneg hl 5,pow_nonneg hl 6,
    pow_nonneg hl 7,pow_nonneg hl 8,pow_nonneg hl 9,pow_nonneg hl 10,
    pow_nonneg hl 11,pow_nonneg hl 12,pow_nonneg hl 13,pow_nonneg hl 14]

theorem gain_bound (hl : 0 ≤ l) (hq : 0 ≤ q) (he : q ≤ l + l^2/40) :
    q * poly q ^ 2 ≤ exp l - 1 := by
  have hi := pow_le_pow_left₀ (poly_pos hq).le (poly_mono hq he) 2
  linarith only [polynomial_bound hl,mul_le_mul he hi (sq_nonneg _)
    (hq.trans he)]

end ShellBound

end PeriodicFronts
