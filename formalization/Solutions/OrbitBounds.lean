module
public import Solutions.FirstHits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction using the two actual physical orbit estimates at one first return
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d ε η T : ℝ} {Φ : ℝ → X d} {W : Window} {U : Evolution d}

/-- Both physical estimates in the statement with common constants. -/
def OrbitBounds (U : Evolution d) (Φ : ℝ → X d) : Prop :=
  ∃ C ν r ρ w : ℝ, 0 < C ∧ 0 < ν ∧ 0 < r ∧ 0 < ρ ∧ 0 < w ∧
    LocalBounds U Φ C ν r ρ ∧ WeightedPhase U Φ C ν r w

theorem Plan.PhysicalControl.orbit_bounds (hc : PhysicalControl ε U Φ T)
    (hu : Dynamics ε η U) (hp : RegularPeriodic ε η Φ) : OrbitBounds U Φ := by
  obtain ⟨C,r,ρ,w,h⟩ := hc.bounds hu hp
  exact ⟨C,_,r,ρ,w,h⟩

theorem OrbitBounds.stability (h : OrbitBounds U Φ) (hε : 0 < ε) (hη : 0 < η)
    (hu : Dynamics ε η U) (hi : UniqueOrbit ε η Φ) :
    ∀ Ψ : ℝ → X d, Orbit ε η Ψ → StabilityClaims U Ψ := by
  obtain ⟨C,ν,r,ρ,w,hc,hν,hr,hρ,hw,hl,he⟩ := h
  intro Ψ hΨ
  have hs := hi.2 Ψ hΨ
  exact sharpness_of_bounds hε hη hu hΨ.1 hc hν hr hρ hw
    (hs.localBounds hl) (hs.weightedPhase he)

theorem OrbitBounds.classify (h : OrbitBounds U Φ) (hs : floorS d < sLow)
    (hε : 0 < ε) (hη : 0 < η) (hl : ε < (sLow-floorS d)/10) (hr : η ≤ 1/1120)
    (hn : (equilibria d ε η).encard = 1) (hu : Dynamics ε η U)
    (ha : AlternativesAt d ε η W) (hp : FirstReturn W ε η Φ T)
    (he : ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z)
    (ht : FieldCone.transverse U) :
    Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U := by
  obtain ⟨C,ν,r,ρ,_,_,hν,hr',hρ,_,hb,_⟩ := h
  have hi := ha.unique hu hp.1 he
  have ho := hb.open_basin hu.1 hp.1.1 hν hr' hρ
  have hf (q : D d) :
      (∃ x ∈ equilibria d ε η, Tendsto (U q) atTop (𝓝 x)) ∨ q ∈ basin U Φ := by
    rcases ha.recurrent hu he q with hq|hq
    · exact .inl (hq.converges hu)
    exact .inr (hb.meets_orbit hu.1 hp.1.1 hν hr' hρ hq)
  have hc := FieldCone.basin_large hs hε hη hl hr hu.1 ht ho hf
  refine ⟨⟨fun _ => ⟨hn,Φ,hi⟩,fun h => (hs.not_ge h).elim,
    fun h => ((hs.trans threshold_order.2.1).not_ge h).elim⟩,?_,hp.properties hε hη hi hc⟩
  exact fun q => (hf q).imp_right fun hq => ⟨Φ,hp.1,hq⟩

def FirstBounds (d : ℝ) : Prop :=
  ∀ W : Window, Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η),
    ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T → OrbitBounds (evolveX hε hη) Φ

theorem first_bounds_of_compensation (h : CompensationGoal) (hs : floorS d < sLow) :
    FirstBounds d := by
  intro W
  refine (h d hs W).imp ?_
  intro ε η _ _ he hε hη Φ T hp
  have hu := dynamics d hε hη
  exact (he _ hu Φ T hp).orbit_bounds hu hp.1.1

end PeriodicFronts
