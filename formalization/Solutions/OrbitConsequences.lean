module
public import Solutions.CommonOrbit
public import Solutions.BasinCategory
public import Solutions.CoreBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Consequences of hitting the first-return orbit in the actual flow
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {Φ Ψ : ℝ → X d} {U : Evolution d} {W : Window} {T : ℝ}

theorem SameOrbit.basin_eq (h : SameOrbit Φ Ψ) (U : Evolution d) :
    basin U Ψ = basin U Φ := by
  ext q
  simp only [basin,mem_setOf_eq,h.distZero_eq]

theorem SameOrbit.symmetric (h : SameOrbit Φ Ψ) : SameOrbit Ψ Φ := by
  obtain ⟨s,he⟩ := h
  exact ⟨-s,fun t => by rw [he,add_assoc,neg_add_cancel,add_zero]⟩

theorem SameOrbit.compose (h : SameOrbit Φ Ψ) (g : SameOrbit Ψ Y) : SameOrbit Φ Y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨u,hu⟩ := g
  exact ⟨u+s,fun t => by rw [hu,hs,add_assoc]⟩

theorem UniqueOrbit.classes (h : UniqueOrbit ε η Φ)
    (hY : Orbit ε η Y) (hΨ : Orbit ε η Ψ) : SameOrbit Y Ψ :=
  (h.2 _ hY).symmetric.compose (h.2 _ hΨ)

theorem AlternativesAt.full_alternative (h : AlternativesAt d ε η W)
    (hu : Dynamics ε η U) (hp : RegularPeriodic ε η Φ)
    (he : ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z)
    (hc : PhysicalControl ε U Φ T) :
    IsOpen (basin U Φ) ∧ ∀ q : D d,
      (∃ x ∈ equilibria d ε η, Tendsto (U q) atTop (𝓝 x)) ∨ q ∈ basin U Φ := by
  obtain ⟨C,r,ρ,_,_,hν,hr,hρ,_,hl,_⟩ := hc.bounds hu hp
  refine ⟨hl.open_basin hu.1 hp hν hr hρ,fun q => ?_⟩
  rcases h.recurrent hu he q with hs|hi
  · exact .inl (hs.converges hu)
  exact .inr (hl.meets_orbit hu.1 hp hν hr hρ hi)

theorem Plan.FirstReturn.properties (h : FirstReturn W ε η Φ T)
    (hε : 0 < ε) (hη : 0 < η) (h₁ : UniqueOrbit ε η Φ) (hb : BasinLarge U Φ) :
    OrbitProperties ε η U := by
  intro Ψ hΨ
  have hi := h₁.2 _ hΨ
  refine ⟨?_,hΨ.1.frontShape hε hη,T,hi.least h.2.2.1,hi.circuit h.1.1 hΨ.1 h.2.2.2.1⟩
  unfold BasinLarge
  rw [hi.basin_eq]
  exact hb

theorem AlternativesAt.classify (h : AlternativesAt d ε η W)
    (hs : floorS d < sLow) (hε : 0 < ε) (hη : 0 < η)
    (hl : ε < (sLow-floorS d)/10) (hr : η ≤ 1/1120)
    (hn : (equilibria d ε η).encard = 1)
    (hu : Dynamics ε η U) (hp : FirstReturn W ε η Φ T)
    (he : ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z)
    (hc : PhysicalControl ε U Φ T) (ht : FieldCone.transverse U) :
    Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U := by
  have hi := h.unique hu hp.1 he
  obtain ⟨ho,ha⟩ := h.full_alternative hu hp.1.1 he hc
  have hb := FieldCone.basin_large hs hε hη hl hr hu.1 ht ho ha
  refine ⟨⟨fun _ => ⟨hn,Φ,hi⟩,fun hh => (hs.not_ge hh).elim,
    fun hh => ((hs.trans threshold_order.2.1).not_ge hh).elim⟩,?_,
      hp.properties hε hη hi hb⟩
  intro q
  exact (ha q).imp_right (fun hq => ⟨Φ,hp.1,hq⟩)

end PeriodicFronts
