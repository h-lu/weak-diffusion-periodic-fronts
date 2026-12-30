module
public import Solutions.TransportSoft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The current in the weighted transport inequality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

def current (ε e : ℝ) (β W h : ST) : ST := fun t x =>
  ε * W t x * first e h t x - factor ε β W t x * soft e (h t x)

def divergence (ε e : ℝ) (β W h : ST) : ST := fun t x =>
  ε * W t x * second e h t x - W t x * β t x * first e h t x -
    (ε * spatialD (spatialD W) t x + β t x * spatialD W t x +
      W t x * spatialD β t x) * soft e (h t x)

def productRate (ε e : ℝ) (h β j W P : ST) : ST := fun t x =>
  P t x * soft e (h t x) + W t x * (Mix.Kato.sign e (h t x)*rate ε h β j t x)

def edge (h : ST) : ST := fun t x => |spatialD h t x| + |h t x|

theorem Drift.current_deriv (d : Drift ε h β j) (w : Test W P) (he : 0 < e)
    (ht : 0 < t) (x : ℝ) : HasDerivAt (current ε e β W h t)
      (divergence ε e β W h t x) x := by
  have h₁ := (w.smooth.dx t ht x).const_mul ε
  have h₂ := ((w.smooth.dxx t ht x).const_mul ε).fun_add
    ((w.smooth.dx t ht x).fun_mul (d.spatial t ht x))
  refine ((h₁.fun_mul (second_at d.smooth he ht x)).fun_sub
    (h₂.fun_mul (first_at d.smooth he ht x))).congr_deriv ?_
  dsimp only [divergence,Mix.Kato.H]
  ring

theorem Drift.time_deriv (d : Drift ε h β j) (w : Test W P) (he : 0 < e)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => W s x * soft e (h s x)) (productRate ε e h β j W P t x) t :=
  (w.time t ht x).fun_mul (soft_deriv he (d.law t ht x))

theorem Drift.edge_reg (d : Drift ε h β j) : OnStrips (edge h) :=
  (strip_abs d.smooth.one).add (strip_abs d.smooth.zero)

theorem current_bound (he : 0 < e) (hc : endCost ε β W t x ≤ C) (h : ST) :
    |current ε e β W h t x| ≤ C*(edge h t x + e) := by
  have h₁ : |ε*W t x| ≤ C := (le_add_of_nonneg_right (abs_nonneg _)).trans hc
  have h₂ : |factor ε β W t x| ≤ C := (le_add_of_nonneg_left (abs_nonneg _)).trans hc
  have hC := (abs_nonneg _).trans h₁
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (factor _ _ _ _ _),abs_of_pos (soft_pos he _),edge,add_assoc,mul_add C]
  exact add_le_add (mul_le_mul h₁ (first_bound he _ _ _) (abs_nonneg _) hC)
    (mul_le_mul h₂ (soft_upper he _) (soft_pos he _).le hC)

end Transport

end Attract

end PeriodicFronts
