module
public import Solutions.ZoomFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One sequence of coefficient bounds for every reference and every time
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


open SpaceJet

def Uniform (k K L α : ℝ) (D : ℕ → ℝ) : Prop :=
  ∀ (i : Stretched.Index k K) (a b c : ℝ), |a| ≤ L → |b| ≤ L → |c| ≤ L →
    let p := Stretched.pressureFamily i
    Control D (diffusion p) ∧ Control D (drift α p) ∧ Control D (reaction α p) ∧
      Control D (source α p a b c)

theorem uniform (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) (hα : α ≤ 1) :
    ∃ D, Uniform k K L α D := by
  have h₂ (n : ℕ) : Through n (fun i : Slice k K L => diffusion i.press) :=
    (through_p hk hK L n).mul (through_p hk hK L n)
  have h₁ (n : ℕ) : Through n (fun i : Slice k K L => drift α i.press) :=
    ((Through.const _ n).mul (tanh_family n)).mul (h₂ n)
  have h₀ (n : ℕ) : Through n (fun i : Slice k K L => reaction α i.press) :=
    ((((Through.const _ n).mul (tanh_family n)).mul (tanh_family n)).sub
      ((Through.const _ n).mul (weight_family n))).mul (h₂ n)
  obtain ⟨e,_,he⟩ := control h₂
  obtain ⟨f,_,hf⟩ := control h₁
  obtain ⟨g,_,hg⟩ := control h₀
  obtain ⟨h,_,hh⟩ := control (through_source hk hK hL hα)
  refine ⟨fun n => max (max (e n) (f n)) (max (g n) (h n)),fun i a b c ha hb hc => ?_⟩
  let z : Slice k K L := ⟨i,a,b,c,ha,hb,hc⟩
  exact ⟨(he z).mono fun _ => (le_max_left _ _).trans (le_max_left _ _),
    (hf z).mono fun _ => (le_max_right _ _).trans (le_max_left _ _),
    (hg z).mono fun _ => (le_max_left _ _).trans (le_max_right _ _),
    (hh z).mono fun _ => (le_max_right _ _).trans (le_max_right _ _)⟩

theorem Uniform.reference (hu : Uniform k K L α D₁) (h : Reference D₀ W k K ε η)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (t : ℝ) :
    let p := ratio D₀.P.Q t
    Control D₁ (diffusion p) ∧ Control D₁ (drift α p) ∧ Control D₁ (reaction α p) ∧
      Control D₁ (source α p a b c) := by
  obtain ⟨i,hi⟩ := h.pressure_index t
  rw [hi]
  exact hu i _ _ _ ha hb hc


end Zoom

end PastFlow

end Attract

end PeriodicFronts
