module
public import Solutions.GaugeCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The source in the centered equation vanishes at least linearly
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

namespace Barrier
variable {α β p₀ : ℝ}


def supply (k : ℝ) := 1+(1/k)^2+1/k

theorem supply_pos (hk : 0 < k) : 0 < supply k := by unfold supply; positivity

theorem force_le (hk : 0 < k) (hx : x ∈ openLevels) (hp : 0 ≤ p₀) (hu : p₀ ≤ B x/k)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) :
    |a*B x + b*p₀^2 + c*p₀| ≤ supply k*L*cap weight x := by
  have hl := (abs_nonneg _).trans ha
  have he := B_pos hx
  have hv : p₀ ≤ 1/k*B x := by rwa [div_mul_eq_mul_div,one_mul]
  have hs : p₀^2 ≤ (1/k)^2*B x := by
    apply (pow_le_pow_left₀ hp hv 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (show B x^2 ≤ B x by
      rw [sq]
      exact mul_le_of_le_one_left he.le (B_le_one _)) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (inner hx) (mul_nonneg (supply_pos hk).le hl))
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos he,abs_of_nonneg (sq_nonneg p₀),abs_of_nonneg hp]
  unfold supply
  linarith only [mul_le_mul_of_nonneg_right ha he.le,mul_le_mul hb hs (sq_nonneg _) hl,
    mul_le_mul hc hv hp hl]

theorem pointwise (hm : Zoom.Motion ε L Q n t) (he : 0 < ε) (hk : 0 < k)
    (hx : x ∈ openLevels) (hp : 0 ≤ inverseSlope Q t x) (hu : inverseSlope Q t x ≤ B x/k) :
    ∃ v, HasDerivWithinAt (fun u => n u x) v (Iic t) t ∧
      |v - ε*inverseSlope Q t x^2*deriv (deriv (n t)) x| ≤ ε*(supply k*L)*cap weight x := by
  obtain ⟨_,a,b,c,ha,hb,hc,hd⟩ := hm
  refine ⟨_,hd x hx,?_⟩
  have hh := force_le hk hx hp hu ha hb hc
  rw [show ε*(inverseSlope Q t x^2*deriv (deriv (n t)) x+a*B x+b*inverseSlope Q t x^2+c*inverseSlope Q t x)-
    ε*inverseSlope Q t x^2*deriv (deriv (n t)) x =
      ε*(a*B x+b*inverseSlope Q t x^2+c*inverseSlope Q t x) by ring,abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left hh he.le).trans_eq (by ring)


end Barrier

end Gauge

end PastFlow

end Attract

end PeriodicFronts
