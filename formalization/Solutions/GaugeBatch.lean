module
public import Solutions.GaugeDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform subsequences of normalized histories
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


structure UniformBatch (A : ℕ → Sample d) (W : Window) (k K L C : ℝ) : Prop
    extends Batch A W k K where
  grad_pos : 0 < L
  bound_pos : 0 < C
  est : ∀ i, (A i).Estimated W k K L (unitC k)
  weighted : ∀ i, ∀ t ≤ (A i).cutoff, Weighted ((A i).shape t) C

theorem Batch.uniform (h : Batch A W k K) :
    ∃ (σ : ℕ → ℕ) (L C : ℝ), StrictMono σ ∧ UniformBatch (A ∘ σ) W k K L C := by
  obtain ⟨L,hL,he⟩ := Sample.eventually_estimated h
  obtain ⟨σ,hσ,hg⟩ := extraction_of_frequently_atTop he.frequently
  obtain ⟨C,hC,hc⟩ := Sample.shape_bound (h.valid 0).pos (h.valid 0).big hL
  have hp := unitC_pos (h.valid 0).pos
  exact ⟨σ,L,C*unitC k,hσ,h.along hσ,hL,mul_pos hC hp,hg,fun i => hc (hg i) hp⟩

theorem UniformBatch.along (h : UniformBatch A W k K L C) (hσ : StrictMono σ) :
    UniformBatch (A ∘ σ) W k K L C :=
  ⟨h.toBatch.along hσ,h.grad_pos,h.bound_pos,fun i => h.est (σ i),fun i => h.weighted (σ i)⟩

theorem UniformBatch.pos (h : UniformBatch A W k K L C) : 0 < k := (h.valid 0).pos
theorem UniformBatch.big (h : UniformBatch A W k K L C) : 0 < K := (h.valid 0).big

def Past (A : ℕ → Sample d) (T : ℕ → ℝ) := ∀ i, T i ≤ (A i).cutoff

theorem Past.along (h : Past A T) (σ : ℕ → ℕ) : Past (A ∘ σ) (T ∘ σ) := fun i => h (σ i)

structure Snapshot (A : ℕ → Sample d) (T : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  past : Past A T
  smooth : Mix.Smooth f
  jets : ∀ n : ℕ, ContinuousLimit openLevels
    (fun i => iteratedDeriv n ((A i).shape (T i))) (iteratedDeriv n f)

theorem UniformBatch.extract (h : UniformBatch A W k K L C) (ht : Past A T) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f, Snapshot (A ∘ σ) (T ∘ σ) f := by
  have hs := fun i => (h.valid i).shape_smooth (T i)
  have he (n : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ i x,
      |iteratedDeriv n (Zoom.warp weight ((A i).shape (T i))) x| ≤ D := by
    obtain ⟨D,hD,hd⟩ := Sample.spatial h.pos h.big h.grad_pos n
    have hu := unitC_pos h.pos
    exact ⟨D*unitC k,mul_pos hD hu,fun i => hd (h.est i) hu _ (ht i)⟩
  obtain ⟨σ,hσ,f,hf,hh⟩ := compact_spatial hs he
  exact ⟨σ,hσ,f,ht.along σ,hf,hh⟩

def NoUniform (d : ℝ) := ∀ (W : Window) (k K L C : ℝ) (A : ℕ → Sample d),
  UniformBatch A W k K L C → False

theorem NoUniform.no_sequence (h : NoUniform d) : NoSequence d := by
  intro W k K A ha
  obtain ⟨_,_,_,_,hu⟩ := ha.uniform
  exact h _ _ _ _ _ _ hu


end Gauge

end PastFlow

end Attract

end PeriodicFronts
