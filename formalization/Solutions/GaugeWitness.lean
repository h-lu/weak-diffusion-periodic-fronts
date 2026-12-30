module
public import Solutions.GaugeSnapshot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A nonzero smooth trace from the interior lower bound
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


theorem UniformBatch.witness (h : UniformBatch A W k K L C) :
    ∃ (σ : ℕ → ℕ) (T : ℕ → ℝ) (f : ℝ → ℝ),
      StrictMono σ ∧ Snapshot (A ∘ σ) T f ∧ ¬EqOn f (fun _ => 0) openLevels := by
  obtain ⟨δ,hδ,hh⟩ := Sample.retention h.pos h.big h.grad_pos
  choose T ht x hx hb he using fun i => hh (h.est i)
  obtain ⟨σ,hσ,f,hf⟩ := h.extract (T := T) ht
  refine ⟨σ,T ∘ σ,f,hσ,hf,fun hz => ?_⟩
  obtain ⟨i,hi⟩ := (hf.vanishing hz h.pos hδ).exists
  exact he (σ i) (hi _ (hx _) (hb _))

theorem Snapshot.transfer_zero (h : Snapshot A T f) (h' : Snapshot A U g)
    (he : ∀ x ∈ openLevels, Tendsto (fun i =>
      (A i).shape (T i) x - (A i).shape (U i) x) atTop (𝓝 0)) :
    EqOn f g openLevels := by
  intro x hx
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h.values.point hx).sub (h'.values.point hx)) (he x hx))

theorem Snapshot.zero_test (h : Snapshot A T f) (hb : Batch A W k K)
    (he : EqOn f (fun _ => 0) levels) : EqOn f (fun _ => 0) openLevels := by
  intro x hx
  rcases le_total 0 x with hu|hu
  · exact he (show x ∈ levels from ⟨hu,hx.2⟩)
  exact (h.even hb hx).symm.trans (he (show -x ∈ levels from
    ⟨neg_nonneg.mpr hu,by linarith only [hx.1]⟩))


end Gauge

end PastFlow

end Attract

end PeriodicFronts
