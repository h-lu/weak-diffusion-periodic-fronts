module
public import Solutions.StrongSegment
public import Solutions.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The one-period estimates for every first return in the small-parameter regime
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

variable {W : Window} {n : ST}

theorem profile_flight (hε : 0 < ε) (hη : 0 < η) (hc : RegularPeriodic ε η Φ)
    (ht : 0 < T) (hp : Function.Periodic Φ T) (c : ProfileControl ε ν M K Φ n)
    (hν : 0 < ν) (hv : ν = edgeRate ε Φ T) :
    ∃ V δ, Flight ν T (ε*ν^2*T/2) V δ (evolveX hε hη) Φ := by
  obtain ⟨L,hl,ρ,hr,he⟩ := Strong.segment_lip c hc hε hη hν T
  exact flight_of_segment c hc ht hp hε hη hν hv hl hr he

def Equipped (ε η : ℝ) (Φ : ℝ → X d) (T : ℝ) :=
  0 < edgeRate ε Φ T ∧ ∃ M K n, ProfileControl ε (edgeRate ε Φ T) M K Φ n

theorem equipped_small (hs : floorS d < sLow) (W : Window) :
    Small fun ε η => ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T → Equipped ε η Φ T := by
  obtain ⟨k,K,B,hk,hK,hB,he⟩ := tails_goal d hs W
  refine he.imp ?_
  intro ε η _ _ h Φ T hp
  obtain ⟨hi,hl⟩ := h Φ T hp
  exact ⟨hk.trans_le hi.1,profile_control hp.1.1 hK hB hl⟩

theorem first_flight (hs : floorS d < sLow) (W : Window) :
    Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η), ∀ Φ : ℝ → X d, ∀ T,
      FirstReturn W ε η Φ T →
      let ν := edgeRate ε Φ T
      ∃ V δ, Flight ν T (ε*ν^2*T/2) V δ (evolveX hε hη) Φ := by
  refine (equipped_small hs W).imp ?_
  intro ε η _ _ h hε hη Φ T hp
  obtain ⟨hv,M,K,n,he⟩ := h _ _ hp
  exact profile_flight hε hη hp.1.1 hp.2.2.1.1 hp.2.2.1.2.1 he hv rfl

end Attract

end PeriodicFronts
