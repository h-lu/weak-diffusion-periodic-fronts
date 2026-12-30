module
public import Solutions.TwinOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Freezing the primitives on bounded time intervals at moving levels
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

namespace Family.Valid
variable (h₀ : A.Valid W V k K)
include h₀

theorem freeze_pair (hh : Trace A T f) (hu : Offset T U C) (hx : x ∈ levels) :
    Tendsto (fun y : ℕ × ℝ => ((A.H y.1).first (U y.1) y.2,(A.H y.1).height (U y.1) y.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (f x,profile f x)) := by
  apply tendsto_of_subseq_tendsto
  intro z hz
  have hi : Tendsto (fun n => (z n).1) atTop atTop := tendsto_fst.comp hz
  have hy : Tendsto (fun n => (z n).2) atTop (𝓝 x) := tendsto_snd.comp hz
  obtain ⟨σ,hσ,hj⟩ := strictMono_subseq_of_tendsto_atTop hi
  obtain ⟨τ,hτ,g,hg⟩ := (h₀.along hj).extract (U ∘ ((fun n => (z n).1) ∘ σ))
  have ht := hj.comp hτ
  obtain ⟨h₁,h₂⟩ := (h₀.along ht).offset_eq (hh.along ht) (hu.along ht) hg
  rw [h₁ hx,h₂ hx]
  have he := hy.comp (hσ.comp hτ).tendsto_atTop
  exact ⟨σ ∘ τ,(hg.first.along (levels_open hx) tendsto_id he).prodMk_nhds
    (hg.height.along (levels_open hx) tendsto_id he)⟩

theorem freeze_first (hh : Trace A T f) (hu : Offset T U C) :
    ContinuousLimit levels (fun i => (A.H i).first (U i)) f :=
  fun _ hx => continuousAt_fst.tendsto.comp (h₀.freeze_pair hh hu hx)

theorem freeze_height (hh : Trace A T f) (hu : Offset T U C) :
    ContinuousLimit levels (fun i => (A.H i).height (U i)) (profile f) :=
  fun _ hx => continuousAt_snd.tendsto.comp (h₀.freeze_pair hh hu hx)

end Family.Valid

end Twin

end PeriodicFronts
