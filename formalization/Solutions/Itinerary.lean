module
public import Solutions.Alternating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The itinerary alternative on the full physical state space

One common duration bound and one error function work simultaneously
for every physical initial state at a fixed signed mass.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η δ γ : ℝ}

def itineraryBound (d : ℝ) := if floorS d < sLow then (sLow-floorS d)/16 else 1

theorem itineraryBound_pos (d : ℝ) : 0 < itineraryBound d := by
  unfold itineraryBound
  split
  · exact div_pos (sub_pos.mpr ‹_›) (by norm_num)
  exact one_pos

def itineraryAt (d ε η : ℝ) (W : Window) :=
  ∀ U : Evolution d, Dynamics ε η U → ∀ q : D d,
    Settled ε η U q ∨
    (floorS d < sZero ∧ Middle (omega U q) (W.error ε η)) ∨
    (floorS d < sLow ∧ ∃ Y : ℝ → X d, Alternating W ε η Y ∧ range Y ⊆ omega U q)

def enoughWindow (d ε η δ : ℝ) :=
  ∀ W : Window, W.short ≤ 1/40 → legTime d (itineraryBound d)+1 ≤ W.long →
    δ ≤ W.error ε η → itineraryAt d ε η W

theorem compression_small : Small fun ε _ => 5*(4*ε/7) < (-eL)^3 := by
  have hh := neg_pos.mpr outer_signs.1
  exact ⟨(-eL)^3/4,1,by positivity,one_pos,fun _ _ h => by linarith [h.2.1,h.1]⟩

theorem itinerary_fixed (d : ℝ) (hδ : 0 < δ) : Small fun ε η => enoughWindow d ε η δ := by
  rcases le_or_gt sZero (floorS d) with hS|hS
  · exact compression_small.imp fun _ _ hε hη he _ _ _ _ _ hu q =>
      .inl (hu.large_floor hε hη hS he q)
  let γ := itineraryBound d
  have hγ : 0 < γ := itineraryBound_pos d
  obtain ⟨r,hr,hs⟩ := door_size (lt_min (show 0 < δ/20 by positivity)
    (show 0 < γ/4 by positivity))
  have h₁ : 20*r ≤ δ := by linarith [(lt_min_iff.mp hr.2).1]
  have h₂ := slab_small (hS.trans threshold_order.2.2).le hr.1 (by linarith [hs.small])
  have h₃ := (visc_zero.const_mul 4).eventually_lt_const
    (show 4*0 < γ*separation d γ by rw [mul_zero]; exact mul_pos hγ (separation_pos d hγ))
  apply small_iff.mpr
  filter_upwards [positive_params,compression_small.ev,h₂.ev,h₃,
    (fast_small hr.1).ev,(confined_small d hδ).ev] with z hz he hh hv hf hc
  intro W hshort hlong herr U hu q
  have hi := hu.invariant hz.1 hz.2 q
  have hb := hh _ hi
  by_cases hbt : BetweenFolds (omega U q)
  · rcases hc U hu q ⟨r,hb⟩ hbt with hn|hn
    · exact Or.inl hn
    exact .inr (.inl ⟨hS,fun p hp => (hn _ hp).trans herr⟩)
  rcases lt_or_ge (floorS d) sLow with hl|hl
  · have hm : floorS d + 8*γ ≤ sLow - 20*r := by
      have hγ' : γ = (sLow-floorS d)/16 := ite_eq_left hl
      linarith only [hγ',(lt_min_iff.mp hr.2).2,hγ]
    have hp := fun Y (hy : CompleteIn z.1 z.2 (omega U q) Y) =>
      hi.passages hb hs hf hγ hm hv hy
    exact .inr (.inr ⟨hl,hi.alternating hp hbt hshort hlong (h₁.trans herr)⟩)
  rcases hu.left_or_middle hz.1 hz.2 hl he q with hn|hn
  · exact Or.inl hn
  exact False.elim (hbt (hi.upper_confined hb hs hf hn.2))

theorem itinerary_goal : ItineraryGoal := by
  intro d
  have hh : ∀ δ : ℝ, 0 < δ → Small fun u v => ∃ r ∈ Ioo (0:ℝ) δ, enoughWindow d u v r :=
    fun _ hδ => (itinerary_fixed d (half_pos hδ)).imp fun _ _ _ _ he =>
      ⟨_,⟨half_pos hδ,half_lt_self hδ⟩,he⟩
  obtain ⟨e,he,he'⟩ := vanishing_choice (A := enoughWindow d) hh
  have hl := legTime_pos d (itineraryBound_pos d)
  let W : Window := ⟨1/40,legTime d (itineraryBound d)+1,e,by norm_num,by linarith,he⟩
  exact ⟨W,he'.imp fun _ _ _ _ h => h W le_rfl le_rfl le_rfl⟩

end PeriodicFronts
