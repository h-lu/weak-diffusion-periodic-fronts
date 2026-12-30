module
public import Solutions.GaugeEligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common diffusion lower bound for the two endpoint powers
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


def cap (α x : ℝ) := B x ^ α
def damping (K : ℝ) := (1/K)^2*(1/2)

theorem damping_pos (hK : 0 < K) : 0 < damping K := by unfold damping; positivity

theorem cap_eq (α : ℝ) : cap α = Mix.power (-α) := by
  ext x
  simp only [Mix.power,cap,neg_neg]

theorem half_eq (x : ℝ) : cap (1/2) x = √(B x) := (Real.sqrt_eq_rpow _).symm

theorem smooth (α : ℝ) : Mix.Smooth (cap α) := by
  rw [cap_eq]
  exact Mix.power_smooth _

theorem positive (α : ℝ) (hx : x ∈ openLevels) : 0 < cap α x := Real.rpow_pos_of_pos (B_pos hx) _

theorem inner (hx : x ∈ openLevels) : B x ≤ cap weight x := by
  simpa only [cap,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (B_pos hx) (B_le_one _) weight_mem.2.le

theorem outer (hx : x ∈ openLevels) : cap weight x ≤ √(B x) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge (B_pos hx) (B_le_one _) (by norm_num [weight])

theorem concave (hα : α = 1/2 ∨ α = weight) (hx : x ∈ openLevels) :
    (1/2)*cap α x ≤ -(B x^2 * deriv (deriv (cap α)) x) := by
  have hu : (1/2) ≤ 2*α*B x+4*α*(1-α)*x^2 := by
    have hb := B_pos hx
    rcases hα with rfl|rfl <;> unfold B at hb ⊢ <;> norm_num [weight]
    linarith only [hb]
  have hh := mul_le_mul_of_nonneg_right hu (positive α hx).le
  have he := Mix.dxx_eq (smooth α) hx
  rw [cap_eq,Mix.dxx_power _ hx,Mix.dx_power _ hx] at he
  rw [cap_eq] at hh ⊢
  linarith only [he,hh]

theorem gain (hK : 0 < K) (hα : α = 1/2 ∨ α = weight) (hx : x ∈ openLevels)
    (hp : B x/K ≤ p₀) : damping K*cap α x ≤ -(p₀^2 * deriv (deriv (cap α)) x) := by
  have hb := B_pos hx
  have hh := concave hα hx
  have hv : 0 ≤ -deriv (deriv (cap α)) x := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hb)
    rw [mul_neg]
    exact (mul_nonneg (by norm_num) (positive _ hx).le).trans hh
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (1/K))
  have h₂ : (1/K)^2*B x^2 ≤ p₀^2 := by
    rw [← mul_pow,div_mul_eq_mul_div,one_mul]
    exact pow_le_pow_left₀ (div_pos hb hK).le hp 2
  unfold damping
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hv]


end Barrier

end Gauge

end PastFlow

end Attract

end PeriodicFronts
