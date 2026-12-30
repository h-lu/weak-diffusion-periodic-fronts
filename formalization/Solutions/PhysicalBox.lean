module
public import Solutions.OrbitConsequences
public import Solutions.TruePeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Intersecting the small-parameter estimates for the two physical theorems
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

/-- The two return estimates still required at low mass. The first is a
coincidence of states, and the second concerns only the actual evolution. -/
def ReturnEstimates (d : ℝ) : Prop :=
  ∀ W : Window, Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η),
    ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
      (∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z) ∧
      PhysicalControl ε (evolveX hε hη) Φ T

/-- The representatives and the scales used in this reduction come from
the constructed return section. No orbit or flow is postulated here. -/
theorem ReturnEstimates.common (h : ReturnEstimates d) (hs : floorS d < sLow) :
    ∃ W : Window, Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η),
      AlternativesAt d ε η W ∧ ∃ Φ : ℝ → X d, ∃ T, FirstReturn W ε η Φ T ∧
        UniqueOrbit ε η Φ ∧ (∀ Z, Alternating W ε η Z → Φ 0 ∈ range Z) ∧
        PhysicalControl ε (evolveX hε hη) Φ T := by
  obtain ⟨W,hw⟩ := common_window hs
  refine ⟨W,(hw.and (h W)).imp ?_⟩
  rintro ε η hε hη ⟨⟨ha,Φ,T,hp⟩,he⟩ _ _
  obtain ⟨hi,hc⟩ := he hε hη Φ T hp
  exact ⟨ha,Φ,T,hp,ha.unique (dynamics d hε hη) hp.1 hi,hi,hc⟩

theorem ReturnEstimates.period (h : ReturnEstimates d) (hs : floorS d < sLow) :
    PeriodLimit d := by
  obtain ⟨_,hh⟩ := h.common hs
  refine period_limit_of_class hs (hh.imp ?_)
  intro ε η hε hη he Y Z hY hZ
  obtain ⟨_,_,_,_,hu,_⟩ := he hε hη
  exact hu.classes hY hZ

theorem ReturnEstimates.stability (h : ReturnEstimates d) (hs : floorS d < sLow) :
    Small fun ε η => ∃ U : Evolution d, WellPosed ε η U ∧
      (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
      ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ := by
  obtain ⟨_,hh⟩ := h.common hs
  refine hh.imp ?_
  intro ε η hε hη he
  obtain ⟨_,Φ,T,hp,hu,_,hc⟩ := he hε hη
  have hU := dynamics d hε hη
  refine ⟨_,hU.1.1,⟨Φ,hu,T,hp.2.2.1⟩,fun Ψ hΨ => ?_⟩
  exact hc.all_shifts hε hη hU hp.1.1 hΨ.1 (hu.2 Ψ hΨ)

theorem ReturnEstimates.classification (h : ReturnEstimates d) (hs : floorS d < sLow)
    (ht : Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η),
      FieldCone.transverse (evolveX (d := d) hε hη)) : ClassificationAt d := by
  obtain ⟨W,hh⟩ := h.common hs
  obtain ⟨a,ha,he⟩ := equilibrium_counts d
  suffices hx : Small fun ε η => ∃ U : Evolution d, WellPosed ε η U ∧
      Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U by
    obtain ⟨u,v,hu,hv,hb⟩ := hx
    exact ⟨u,v,hu,hv,hb,fun _ => h.period hs⟩
  apply small_iff.mpr
  filter_upwards [positive_params,hh.ev,ht.ev,visc_zero.eventually_lt_const ha,
    visc_zero.eventually_lt_const (div_pos (sub_pos.mpr hs) (by norm_num : (0:ℝ)<10)),
    relax_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/1120)]
    with z hz hr htr h₁ h₂ h₃
  obtain ⟨hw,Φ,T,hp,_,hi,hc⟩ := hr hz.1 hz.2
  have hU := dynamics d hz.1 hz.2
  exact ⟨_,hU.1.1,hw.classify hs hz.1 hz.2 h₂ h₃.le ((he _ ⟨hz.1,h₁⟩ _ hz.2).1 hs)
    hU hp hi hc (htr hz.1 hz.2)⟩

end PeriodicFronts
