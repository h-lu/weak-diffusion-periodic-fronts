module
public import Solutions.PastWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous limits over chains of increasing length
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

/-- One filter for all normalized components, spatial points, and past periods. -/
abbrev horizon : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

theorem horizon_le : horizon ≤ atTop := Ultrafilter.of_le _

theorem compact_limit {α : Type*} [TopologicalSpace α] {S : Set α} {F : ℕ → α}
    (hs : IsCompact S) (h : ∀ᶠ i in horizon, F i ∈ S) :
    ∃ x ∈ S, Tendsto F horizon (𝓝 x) :=
  hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map F) h

theorem bounded_limit {F : ℕ → ℝ} (h : ∀ᶠ i in horizon, |F i| ≤ C) :
    Tendsto F horizon (𝓝 (limUnder horizon F)) := by
  obtain ⟨x,_,hx⟩ := compact_limit (F := F) (isCompact_Icc (a := -C) (b := C))
    (h.mono fun _ h₀ => abs_le.mp h₀)
  rwa [hx.limUnder_eq]

def Vector.limit (U : ℕ → Vector) : Vector where
  e t := limUnder horizon (fun i => (U i).e t)
  G t x := limUnder horizon (fun i => (U i).G t x)
  h t x := limUnder horizon (fun i => (U i).h t x)
  k t x := limUnder horizon (fun i => (U i).k t x)

def Controlled (U : ℕ → Vector) : Prop :=
  ∀ t : ℝ, ∃ C, ∀ᶠ i in horizon, (U i).Control C (Icc (t-1) (t+1))

variable {U₀ : ℕ → Vector}

theorem Controlled.size (h : Controlled U₀) (t : ℝ) :
    ∃ C, ∀ᶠ i in horizon, (U₀ i).Size C t := by
  obtain ⟨C,hc⟩ := h t
  exact ⟨C,hc.mono fun _ hi => hi.size _ ⟨by linarith,by linarith⟩⟩

theorem Controlled.field (h : Controlled U₀) (t : ℝ) :
    Tendsto (fun i => (U₀ i).e t) horizon (𝓝 ((Vector.limit U₀).e t)) := by
  obtain ⟨C,hc⟩ := h.size t
  exact bounded_limit (hc.mono fun _ hi => hi.field)

theorem Controlled.mass (h : Controlled U₀) (t x : ℝ) :
    Tendsto (fun i => (U₀ i).G t x) horizon (𝓝 ((Vector.limit U₀).G t x)) := by
  obtain ⟨C,hc⟩ := h.size t
  exact bounded_limit (hc.mono fun _ hi => hi.mass x)

theorem Controlled.first (h : Controlled U₀) (t x : ℝ) :
    Tendsto (fun i => (U₀ i).h t x) horizon (𝓝 ((Vector.limit U₀).h t x)) := by
  obtain ⟨C,hc⟩ := h.size t
  exact bounded_limit (hc.mono fun _ hi => hi.first x)

theorem Controlled.second (h : Controlled U₀) (t x : ℝ) :
    Tendsto (fun i => (U₀ i).k t x) horizon (𝓝 ((Vector.limit U₀).k t x)) := by
  obtain ⟨C,hc⟩ := h.size t
  exact bounded_limit (hc.mono fun _ hi => hi.second x)

end PastFlow

end Attract

end PeriodicFronts
