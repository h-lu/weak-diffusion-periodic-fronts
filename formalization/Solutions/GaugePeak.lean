module
public import Solutions.GaugeSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A strictly positive limiting variance on selected full turns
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

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}

open Reset


structure PeakTurn (A : ℕ → Sample d) (R : ℝ → ℝ) (N : ℕ → ℤ) (f : ℝ → ℝ) : Prop where
  earlier : Earlier A N
  trace : Snapshot A ((diagonal A).start N) f
  pos : 0 < spread R f
  bound : ∀ i, -(A i).ε ≤
    (A i).balance R ((diagonal A).start N i) ((diagonal A).finish N i)

theorem PeakTurn.along (hp : PeakTurn A R N f) (hσ : StrictMono σ) :
    PeakTurn (A ∘ σ) R (N ∘ σ) f :=
  ⟨hp.earlier.along σ,hp.trace.along hσ,hp.pos,fun i => hp.bound (σ i)⟩

namespace UniformBatch
variable (h : UniformBatch A W k K L C)
include h

theorem peak_of_selected {J : ℕ → ℤ} (hr : Law d F w v) (hj : ∀ i, J i ≤ (A i).last)
    (hg : Snapshot A ((diagonal A).start J) g) (hne : ¬EqOn g (fun _ => 0) openLevels)
    (hs : Selected A (Reset.ρ F w v) N) (hf : Snapshot A ((diagonal A).start N) f) :
    PeakTurn A (Reset.ρ F w v) N f := by
  have hu := h.freeze hf (h.finish_past hs.1) (h.complete N)
  have hv := (hu.spread_limit h hr).add (h.approach.2.1.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hv
  refine ⟨hs.1,hf,(hg.spread_pos h hr hne).trans_le ?_,hs.balance h.toBatch⟩
  exact le_of_tendsto_of_tendsto (hg.spread_limit h hr) hv
    (Eventually.of_forall fun i => hs.2 i (J i) (hj i))

theorem peak (hr : Law d F w v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ N f, PeakTurn (A ∘ σ) (Reset.ρ F w v) N f := by
  obtain ⟨σ,J,g,hσ,hj,hg,hne⟩ := h.arrival
  have h₁ := h.along hσ
  obtain ⟨N,hs⟩ := h₁.select hr
  obtain ⟨τ,hτ,f,hf⟩ := h₁.extract (h₁.start_past hs.1)
  exact ⟨σ ∘ τ,hσ.comp hτ,N ∘ τ,f,(h₁.along hτ).peak_of_selected (J := J ∘ τ) hr
    (fun i => hj (τ i)) (hg.along hτ) hne (hs.along τ) hf⟩

end UniformBatch


end Gauge

end PastFlow

end Attract

end PeriodicFronts
