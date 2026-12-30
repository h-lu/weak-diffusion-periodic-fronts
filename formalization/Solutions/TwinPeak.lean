module
public import Solutions.TwinSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive limiting variance and a lower bound for its rate over selected turns
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

def Coupling.balance (H : Coupling d) (R : ℝ → ℝ) (ε l r : ℝ) :=
  (H.spread R r-H.spread R l)/ε

structure Peak (A : Family d) (R : ℝ → ℝ) (N : ℕ → ℤ) (f : ℝ → ℝ) : Prop where
  trace : Trace A (A.start N) f
  pos : 0 < variance R (profile f)
  bound : ∀ i, -A.ε i ≤ (A.H i).balance R (A.ε i) (A.start N i) (A.finish N i)

theorem Peak.along (hp : Peak A R N f) (hσ : StrictMono σ) :
    Peak (A.along σ) R (N ∘ σ) f :=
  ⟨hp.trace.along hσ,hp.pos,fun i => hp.bound (σ i)⟩

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem large (hs : floorS d < sLow) (hr : Law d F w v)
    (hm : A.NearMax (Reset.ρ F w v) N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i,
      δ ≤ (A.H (σ i)).spread (Reset.ρ F w v) (A.finish N (σ i)) := by
  have hh := h₀.not_small hs hr hm
  rw [Metric.tendsto_nhds] at hh
  push Not at hh
  obtain ⟨δ,hδ,hg⟩ := hh
  obtain ⟨σ,hσ,hl⟩ := extraction_of_frequently_atTop hg
  refine ⟨δ,hδ,σ,hσ,fun i => ?_⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg
    ((h₀.good (σ i)).spread_nonneg hr (h₀.pos _) _)] using hl i

theorem balance_lower (hm : A.NearMax R N) (i : ℕ) :
    -A.ε i ≤ (A.H i).balance R (A.ε i) (A.start N i) (A.finish N i) := by
  rw [balance,le_div_iff₀ (h₀.good i).visc]
  unfold Family.start
  linarith only [hm i (N i)]

theorem peak (hs : floorS d < sLow) (hr : Law d F w v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ N f, Peak (A.along σ) (Reset.ρ F w v) N f := by
  obtain ⟨N,hm⟩ := h₀.select hr
  obtain ⟨δ,hδ,σ,hσ,hl⟩ := h₀.large hs hr hm
  obtain ⟨τ,hτ,f,hf⟩ := (h₀.along hσ).extract (A.start N ∘ σ)
  have ht := hσ.comp hτ
  have hu := (h₀.along ht).spread_limit hr hf ((h₀.complete N).along ht)
  refine ⟨σ ∘ τ,ht,N ∘ (σ ∘ τ),f,hf,hδ.trans_le ?_,fun i => h₀.balance_lower hm (σ (τ i))⟩
  exact ge_of_tendsto hu (Eventually.of_forall fun i => hl (τ i))

end Family.Valid

end Twin

end PeriodicFronts
