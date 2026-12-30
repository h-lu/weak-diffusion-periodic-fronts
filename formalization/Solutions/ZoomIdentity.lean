module
public import Solutions.ModePressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conjugating the primitive equation by a level weight and a hyperbolic coordinate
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


def warp (α : ℝ) (f : ℝ → ℝ) (ξ : ℝ) := Mix.power α (tanh ξ) * f (tanh ξ)
def diffusion (p₁ : ℝ → ℝ) (ξ : ℝ) := p₁ ξ * p₁ ξ
def drift (α : ℝ) (p₁ : ℝ → ℝ) (ξ : ℝ) := (2-4*α)*tanh ξ*diffusion p₁ ξ
def reaction (α : ℝ) (p₁ : ℝ → ℝ) (ξ : ℝ) :=
  (4*α*(α-1)*tanh ξ*tanh ξ - 2*α*stretchWeight ξ)*diffusion p₁ ξ
def source (α : ℝ) (p₁ : ℝ → ℝ) (a b c : ℝ) (ξ : ℝ) :=
  warp α B ξ*(a + b*stretchWeight ξ*diffusion p₁ ξ + c*p₁ ξ)

theorem first (hf : Mix.Smooth f) (α ξ : ℝ) :
    deriv (warp α f) ξ =
      Mix.dx (Mix.power α) (tanh ξ)*f (tanh ξ) +
        Mix.power α (tanh ξ)*Mix.dx f (tanh ξ) :=
  (Mix.dx_tanh ((Mix.power_smooth α).mul hf) ξ).trans
    (Mix.dx_mul (Mix.power_smooth α) hf (stretch_mem ξ))

theorem second (hf : Mix.Smooth f) (α ξ : ℝ) :
    deriv (deriv (warp α f)) ξ =
      Mix.dxx (Mix.power α) (tanh ξ)*f (tanh ξ) +
        2*Mix.dx (Mix.power α) (tanh ξ)*Mix.dx f (tanh ξ) +
        Mix.power α (tanh ξ)*Mix.dxx f (tanh ξ) :=
  (Mix.dxx_tanh ((Mix.power_smooth α).mul hf) ξ).trans
    (Mix.dxx_mul (Mix.power_smooth α) hf (stretch_mem ξ))

theorem equation (hf : Mix.Smooth f) (α : ℝ) (Q : Positions) (t a b c ξ : ℝ) :
    let p := ratio Q t
    let v := inverseSlope Q t (tanh ξ)
    output (diffusion p) (drift α p) (reaction α p) (source α p a b c)
      (warp α f) ξ =
      Mix.power α (tanh ξ)*(v^2*deriv (deriv f) (tanh ξ) +
        a*B (tanh ξ)+b*v^2+c*v) := by
  dsimp only [output]
  rw [first hf,second hf,Mix.dxx_power _ (stretch_mem ξ),Mix.dx_power _ (stretch_mem ξ),
    Mix.dxx_eq hf (stretch_mem ξ),← ratio_identity]
  unfold drift reaction source diffusion warp stretchWeight
  ring


end Zoom

end PastFlow

end Attract

end PeriodicFronts
