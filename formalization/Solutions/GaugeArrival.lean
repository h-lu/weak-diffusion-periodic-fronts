module
public import Solutions.GaugeFreeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Full turns in the past and the nonvanishing arrival trace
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


def diagonal (A : ℕ → Sample d) : Twin.Family d :=
  ⟨fun i => (A i).ε,fun i => (A i).η,fun i => (A i).H⟩

def Earlier (A : ℕ → Sample d) (N : ℕ → ℤ) := ∀ i, N i < (A i).last

theorem Earlier.along (he : Earlier A N) (σ : ℕ → ℕ) : Earlier (A ∘ σ) (N ∘ σ) :=
  fun i => he (σ i)

namespace Batch
variable (h : Batch A W k K)
include h

theorem primary (T : ℕ → ℝ) : ((diagonal A).primary T).Legal W :=
  ⟨h.approach,fun i => ⟨(h.valid i).fst.alt,(h.valid i).fst.inv⟩⟩

theorem during (ht : ∀ i, T i ∈ Icc ((diagonal A).start N i) ((diagonal A).finish N i)) :
    Twin.Offset ((diagonal A).start N) T (2*W.long) :=
  Eventually.of_forall fun i => ⟨(ht i).1,(sub_le_sub (ht i).2 le_rfl).trans
    ((h.valid i).span (N i))⟩

theorem complete (N : ℕ → ℤ) :
    Twin.Offset ((diagonal A).start N) ((diagonal A).finish N) (2*W.long) :=
  h.during fun i => ⟨((h.valid i).start_lt _).le,le_rfl⟩

theorem finish_past (he : Earlier A N) : Past A ((diagonal A).finish N) :=
  fun i => (h.valid i).fst.inc.monotone (by have := he i; omega : 2*(N i+1) ≤ 2*(A i).last)

theorem start_past (he : Earlier A N) : Past A ((diagonal A).start N) :=
  fun i => ((h.valid i).start_lt (N i)).le.trans (h.finish_past he i)

theorem in_past (he : Earlier A N)
    (ht : ∀ i, T i ≤ (diagonal A).finish N i) : Past A T :=
  fun i => (ht i).trans (h.finish_past he i)

theorem preceding (ht : Past A T) :
    ∃ N : ℕ → ℤ, (∀ i, N i ≤ (A i).last) ∧ Past A ((diagonal A).start N) ∧
      Twin.Offset ((diagonal A).start N) T (2*W.long) := by
  choose N hn using fun i => (h.valid i).cover (T i)
  have hp : Past A ((diagonal A).start N) := fun i => (hn i).1.trans (ht i)
  refine ⟨N,fun i => ?_,hp,h.during hn⟩
  have h' : 2*N i ≤ 2*(A i).last := (h.valid i).fst.inc.le_iff_le.mp (hp i)
  omega

end Batch

theorem UniformBatch.arrival (h : UniformBatch A W k K L C) :
    ∃ (σ : ℕ → ℕ) (N : ℕ → ℤ) (f : ℝ → ℝ), StrictMono σ ∧
      (∀ i, N i ≤ (A (σ i)).last) ∧
      Snapshot (A ∘ σ) ((diagonal (A ∘ σ)).start N) f ∧ ¬EqOn f (fun _ => 0) openLevels := by
  obtain ⟨σ,T,f,hσ,ht,hf⟩ := h.witness
  obtain ⟨N,hn,hp,ho⟩ := (h.along hσ).preceding ht.past
  exact ⟨σ,N,f,hσ,hn,(h.along hσ).before ht hp ho,hf⟩


end Gauge

end PastFlow

end Attract

end PeriodicFronts
