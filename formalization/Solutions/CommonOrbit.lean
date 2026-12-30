module
public import Solutions.ClassTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One window for return, arbitrary limit sets, and orbital uniqueness
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {W : Window} {U : Evolution d} {T : ℝ} {Φ Ψ : ℝ → X d}

/-- Every limit set other than a settled one contains an entire alternating
trajectory satisfying the same window estimates as the periodic first return. -/
def AlternativesAt (d ε η : ℝ) (W : Window) : Prop :=
  ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d, Settled ε η U q ∨
    ∃ Z : ℝ → X d, Alternating W ε η Z ∧ range Z ⊆ omega U q

theorem common_window (hs : floorS d < sLow) :
    ∃ W : Window, Small fun ε η => AlternativesAt d ε η W ∧
      ∃ Φ : ℝ → X d, ∃ T, FirstReturn W ε η Φ T := by
  obtain ⟨W,hW⟩ := shared_window d hs
  have h₀ := hs.trans threshold_order.2.1
  refine ⟨W,small_iff.mpr ?_⟩
  filter_upwards [hW.ev,(middle_small h₀).ev,(W.small _ (middleTol_pos h₀)).ev]
    with z hz hm he
  refine ⟨fun U hU q => ?_,hz.2⟩
  rcases hz.1 U hU q with h|⟨_,h⟩|⟨_,h⟩
  · exact .inl h
  · exact .inl (hm U hU q _ he.2.le h)
  exact .inr h

theorem AlternativesAt.meets (h : AlternativesAt d ε η W)
    (hu : Dynamics ε η U) (hp : Orbit ε η Ψ) :
    ∃ Z : ℝ → X d, Alternating W ε η Z ∧ range Z ⊆ range Ψ := by
  have ho := hu.1.omega_periodic hp.1
  rcases h U hu (base (Ψ 0)) with ⟨x,_,he⟩|ha
  · rw [ho] at he
    obtain ⟨t,s,ht⟩ := hp.2
    have h₀ (a : ℝ) : Ψ a = x := mem_singleton_iff.mp (he ▸ mem_range_self a)
    exact (ht ((h₀ t).trans (h₀ s).symm)).elim
  rwa [ho] at ha

/-- It suffices to find one state of the reference orbit in each
alternating range. No backward uniqueness assumption is needed. -/
theorem AlternativesAt.unique (h : AlternativesAt d ε η W)
    (hu : Dynamics ε η U) (hp : Orbit ε η Φ)
    (he : ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z) :
    UniqueOrbit ε η Φ := by
  refine ⟨hp,fun Ψ hΨ => ?_⟩
  obtain ⟨Z,hz,hz'⟩ := h.meets hu hΨ
  obtain ⟨a,ha⟩ := hz' (he Z hz)
  exact hu.1.shared_state hp.1 hΨ.1 ha

theorem AlternativesAt.recurrent (h : AlternativesAt d ε η W)
    (hu : Dynamics ε η U)
    (he : ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z)
    (q : D d) : Settled ε η U q ∨ (omega U q ∩ range Φ).Nonempty := by
  rcases h U hu q with hh|⟨Z,hz,hi⟩
  · exact .inl hh
  exact .inr ⟨_,hi (he Z hz),mem_range_self 0⟩

end PeriodicFronts
