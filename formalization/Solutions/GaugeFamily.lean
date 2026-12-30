module
public import Solutions.GaugeUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction to normalized sample sequences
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


structure Batch (A : ℕ → Sample d) (W : Window) (k K : ℝ) : Prop where
  approach : Approach (fun i => (A i).ε) (fun i => (A i).η)
  valid : ∀ i, (A i).Valid W k K

theorem Batch.along {A : ℕ → Sample d} (h : Batch A W k K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Batch (A ∘ σ) W k K :=
  ⟨⟨fun i => h.approach.1 (σ i),h.approach.2.1.comp hσ.tendsto_atTop,
    h.approach.2.2.comp hσ.tendsto_atTop⟩,fun i => h.valid (σ i)⟩

def NoSequence (d : ℝ) : Prop :=
  ∀ (W : Window) (k K : ℝ) (A : ℕ → Sample d), Batch A W k K → False

theorem NoSequence.no_modes (h : NoSequence d) : NoModes d := by
  intro W k K
  apply small_of_no_bad_sequence
  intro u v ha hn
  have he (i : ℕ) : ∃ A : Sample d, A.ε = u i ∧ A.η = v i ∧ A.Valid W k K := by
    have hu := hn i
    simp only [not_forall,not_not] at hu
    obtain ⟨H,s,P,hp⟩ := hu
    obtain ⟨f,hf⟩ := exists_track hp
    exact hf.normalize
  choose A hu hv hg using he
  exact h W k K A ⟨by simpa only [hu,hv] using ha,hg⟩

theorem reduce_to_samples (hn : NearRigidityGoal) (hh : ∀ d : ℝ, floorS d < sLow → NoSequence d) :
    Classification ∧ Stability :=
  reduce_to_modes hn (fun d hs => (hh d hs).no_modes)


end Gauge

end PastFlow

end Attract

end PeriodicFronts
