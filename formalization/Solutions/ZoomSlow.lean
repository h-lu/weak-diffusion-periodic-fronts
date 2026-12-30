module
public import Solutions.ZoomBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Applying the scalar strip equation at a fixed slow time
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

namespace Zoom
open Interior
variable {ξ α β : ℝ} {p₁ p₂ : ℝ → ℝ} {D₁ : ℕ → ℝ}


def Motion (ε L : ℝ) (Q : Positions) (n : ST) (t : ℝ) : Prop :=
  Mix.Smooth (n t) ∧ ∃ a b c : ℝ, |a| ≤ L ∧ |b| ≤ L ∧ |c| ≤ L ∧ ∀ x ∈ openLevels,
    let v := inverseSlope Q t x
    HasDerivWithinAt (fun u => n u x)
      (ε*(v^2*deriv (deriv (n t)) x + a*B x + b*v^2 + c*v)) (Iic t) t

def slow (α ε : ℝ) (n : ST) (τ : ℝ) := warp α (n (τ/ε))

theorem slow_deriv (hε : 0 < ε) (hf : HasDerivWithinAt f v (Iic (τ/ε)) (τ/ε)) :
    HasDerivWithinAt (fun r => f (r/ε)) (v*(1/ε)) (Iic τ) τ :=
  hf.comp τ ((hasDerivAt_id' τ).div_const ε).hasDerivWithinAt
    (fun _ hu => div_le_div_of_nonneg_right hu hε.le)

theorem Motion.point (hm : Motion ε L D₀.P.Q n (τ/ε))
    (h : Reference D₀ W k K ε η) (hu : Uniform k K L α D₁) :
    Point (K⁻¹*K⁻¹) D₁ (slow α ε n) τ := by
  obtain ⟨hs,a,b,c,ha,hb,hc,hv⟩ := hm
  let p := ratio D₀.P.Q (τ/ε)
  obtain ⟨h₂,h₁,h₀,hf⟩ := hu.reference h ha hb hc (τ/ε)
  refine ⟨diffusion p,drift α p,reaction α p,source α p a b c,?_,h₂,h₁,h₀,hf,fun ξ => ?_⟩
  · intro ξ
    exact mul_self_le_mul_self (inv_nonneg.mpr h.big.le) (h.ratio_range (τ/ε) ξ).1
  have hd := slow_deriv h.visc (hv _ (stretch_mem ξ))
  refine (hd.const_mul (Mix.power α (tanh ξ))).congr_deriv ?_
  dsimp only [p,slow]
  rw [equation hs]
  have he := h.visc
  field_simp

def UnitBound (α : ℝ) (n : ST) (t : ℝ) : Prop :=
  ∀ x ∈ openLevels, |n t x| ≤ B x ^ α

theorem UnitBound.warp_le (h : UnitBound α n t) (ξ : ℝ) : |warp α (n t) ξ| ≤ 1 := by
  have hh := stretch_mem ξ
  rw [warp,abs_mul,abs_of_pos (Mix.power_pos α hh)]
  refine (mul_le_mul_of_nonneg_left (h _ hh) (Mix.power_pos _ hh).le).trans_eq ?_
  rw [Mix.power,← rpow_add (B_pos hh),neg_add_cancel,rpow_zero]


end Zoom

end PastFlow

end Attract

end PeriodicFronts
