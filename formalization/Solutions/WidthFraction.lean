module
public import Solutions.WidthDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational consequence of the mass increment lower bound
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

def cost (a b m y : ℝ) := min ((a/(1+b*y))^2) ((m/y)^2)

theorem nonneg (a b m y : ℝ) : 0 ≤ cost a b m y :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem square_control (hρ : 0 < ρ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (he : v * exp (c/2*(v/ρ)) ≤ a*y)
    (hd : u * (exp (-(c/2*(v/ρ))) + s*(v/ρ))^2 ≤ ρ) :
    u*v^2 ≤ ρ*y^2 * (a/(1+s*a/ρ*y))^2 := by
  have h1 := mul_le_mul_of_nonneg_right he (exp_pos (-(c/2*(v/ρ)))).le
  rw [mul_assoc v,← exp_add,add_neg_cancel,exp_zero,mul_one] at h1
  have hb : 0 < 1+s*a/ρ*y := by positivity
  have h2 : v*(1+s*a/ρ*y) ≤ a*y*(exp (-(c/2*(v/ρ))) + s*(v/ρ)) := by
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hv hb.le) h2 2) hu
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hb 2)]
  linarith only [h3,mul_le_mul_of_nonneg_left hd (sq_nonneg (a*y))]

theorem weighted (hρ : 0 < ρ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 < y) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (he : v * exp (c/2*(v/ρ)) ≤ a*y)
    (hd : u * (exp (-(c/2*(v/ρ))) + s*(v/ρ))^2 ≤ ρ)
    (hm : u*v^2 ≤ ρ*m^2) :
    u*v^2 ≤ ρ*y^2 * cost a (s*a/ρ) m y := by
  rw [cost,mul_min_of_nonneg _ _ (mul_nonneg hρ.le (sq_nonneg y))]
  refine le_min (square_control hρ hu hv hy.le ha hs he hd) ?_
  rw [div_pow,mul_assoc ρ,mul_div_cancel₀ _ (pow_pos hy 2).ne']
  exact hm

end WidthBound

end PeriodicFronts
