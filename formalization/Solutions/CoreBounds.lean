module
public import Solutions.CoreTracking
public import Solutions.PhysicalSharpness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Converting core control to the frozen estimates for all time shifts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {U : Evolution d} {C ν decayRate ρ w T : ℝ} {Φ Ψ : ℝ → X d}

theorem SameOrbit.distZero_eq (h : SameOrbit Φ Ψ) (p : X d) :
    distZero p Ψ = distZero p Φ := by
  obtain ⟨a,ha⟩ := h
  apply le_antisymm
  · apply le_ciInf
    intro t
    have hh := distZero_le p Ψ (t-a)
    rwa [ha,sub_add_cancel] at hh
  · apply le_ciInf
    intro t
    rw [ha]
    exact distZero_le _ _ _

theorem SameOrbit.localBounds (h : SameOrbit Φ Ψ) (hl : LocalBounds U Φ C ν decayRate ρ) :
    LocalBounds U Ψ C ν decayRate ρ := by
  have hd := h.distZero_eq
  obtain ⟨a,ha⟩ := h
  intro θ x hx
  rw [ha] at hx
  obtain ⟨hb,hf⟩ := hl _ x hx
  constructor
  · intro t ht
    rw [hd,ha]
    exact hb t ht
  · intro hw
    rw [ha] at hw
    obtain ⟨s,hs⟩ := hf hw
    refine ⟨s-a,?_⟩
    unfold PhaseLimit
    simp_rw [ha,add_assoc,sub_add_cancel]
    exact hs

theorem SameOrbit.weightedPhase (h : SameOrbit Φ Ψ) (hw : WeightedPhase U Φ C ν decayRate w) :
    WeightedPhase U Ψ C ν decayRate w := by
  obtain ⟨a,ha⟩ := h
  intro θ x hx
  rw [ha] at hx
  obtain ⟨s,hs,hc,he⟩ := hw _ x hx
  have h₁ (t : ℝ) : Ψ (t+(s-a)) = Φ (t+s) := by
    rw [ha,add_assoc,sub_add_cancel]
  refine ⟨s-a,?_,?_,?_⟩
  · unfold PhaseLimit
    simp_rw [h₁]
    exact hs
  · simp_rw [h₁]
    exact hc
  intro t ht
  rw [h₁,ha]
  exact he t ht

/-- The common weight is the exact edge rate of the chosen first return. -/
theorem Plan.PhysicalControl.bounds (h : PhysicalControl ε U Φ T) (hU : Dynamics ε η U)
    (hp : RegularPeriodic ε η Φ) :
    ∃ C decayRate ρ w : ℝ, 0 < C ∧ 0 < edgeRate ε Φ T ∧ 0 < decayRate ∧ 0 < ρ ∧ 0 < w ∧
      LocalBounds U Φ C (edgeRate ε Φ T) decayRate ρ ∧ WeightedPhase U Φ C (edgeRate ε Φ T) decayRate w := by
  obtain ⟨C,r,L,ρ,w,hc,hν,hr,hL,hρ,hw,_,he,k,ψ,ζ,_,_,_,_,_,_,hk⟩ := h
  have hm := le_trackFactor hc r L ζ
  refine ⟨trackFactor C r L ζ,r,ρ,w,hc.trans_le hm,hν,hr,hρ,hw,?_,?_⟩
  · intro θ x hx
    obtain ⟨v,_,hv⟩ := hk θ x hx
    have hi := hv.local_estimate hp hc hν hr hL
    rw [((hU.1.1 (base x)).1.2.2 x rfl).1] at hi
    exact hi
  · intro θ x hx
    obtain ⟨a,ha,ht,hb⟩ := he θ x hx
    refine ⟨a,ha,ht,fun t h₀ => (hb t h₀).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hm (exp_pos _).le)) bot_le

theorem Plan.PhysicalControl.all_shifts (h : PhysicalControl ε U Φ T)
    (hε : 0 < ε) (hη : 0 < η) (hU : Dynamics ε η U)
    (hp : RegularPeriodic ε η Φ) (hq : RegularPeriodic ε η Ψ)
    (hs : SameOrbit Φ Ψ) : StabilityClaims U Ψ := by
  obtain ⟨C,r,ρ,w,hc,hν,hr,hρ,hw,hl,he⟩ := h.bounds hU hp
  exact sharpness_of_bounds hε hη hU hq hc hν hr hρ hw
    (hs.localBounds hl) (hs.weightedPhase he)

end PeriodicFronts
