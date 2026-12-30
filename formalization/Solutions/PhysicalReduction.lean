module
public import Solutions.OrbitBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common parameter rectangle for the original classification and stability conclusions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d : ℝ}

theorem FirstHits.joint (hit : FirstHits d) (hs : floorS d < sLow) (hb : FirstBounds d) :
    Small fun ε η => ∃ U : Evolution d, WellPosed ε η U ∧
      Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U ∧
      (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
      ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ := by
  obtain ⟨W,hw⟩ := common_window hs
  obtain ⟨a,ha,he⟩ := equilibrium_counts d
  apply small_iff.mpr
  filter_upwards [positive_params,hw.ev,(hit W).ev,(hb W).ev,visc_zero.eventually_lt_const ha,
    visc_zero.eventually_lt_const (div_pos (sub_pos.mpr hs) (by norm_num : (0:ℝ)<10)),
    relax_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/1120)]
    with z hz hr hi hc h₁ h₂ h₃
  obtain ⟨ha,Φ,T,hp⟩ := hr
  have hu := dynamics d hz.1 hz.2
  have hZ := hi _ _ hp
  have hB := hc hz.1 hz.2 _ _ hp
  have hU := ha.unique hu hp.1 hZ
  obtain ⟨hC,hA,hP⟩ := hB.classify hs hz.1 hz.2 h₂ h₃.le ((he _ ⟨hz.1,h₁⟩ _ hz.2).1 hs)
    hu ha hp hZ (FieldCone.physical_transverse hz.1 hz.2 d)
  exact ⟨_,hu.1.1,hC,hA,hP,⟨Φ,hU,T,hp.2.2.1⟩,hB.stability hz.1 hz.2 hu hU⟩

theorem FirstHits.classify (hit : FirstHits d) (hs : floorS d < sLow) (hb : FirstBounds d) :
    ClassificationAt d := by
  obtain ⟨a,b,ha,hb,he⟩ := hit.joint hs hb
  refine ⟨a,b,ha,hb,?_,fun _ => hit.period hs⟩
  intro ε η hz
  obtain ⟨U,hu,hc,hd,hp,_⟩ := he ε η hz
  exact ⟨U,hu,hc,hd,hp⟩

theorem physical_reduction (hn : NearRigidityGoal)
    (hb : ∀ d, floorS d < sLow → FirstBounds d) : Classification ∧ Stability := by
  have hit (d : ℝ) (hs : floorS d < sLow) : FirstHits d :=
    first_hits_of_unique fun W => turn_uniqueness_of_near hn d hs W W
  refine ⟨classification_low_floor_iff.mpr (fun d hs => (hit d hs).classify hs (hb d hs)),?_⟩
  intro d hs
  obtain ⟨a,b,ha,hb,he⟩ := (hit d hs).joint hs (hb d hs)
  refine ⟨a,b,ha,hb,?_⟩
  intro ε η hz
  obtain ⟨U,hu,_,_,_,hp⟩ := he ε η hz
  exact ⟨U,hu,hp⟩

theorem physical_of_dissipation (he : EntropyGoal) (hm : MassFormGoal)
    (hc : CompensationGoal) : Classification ∧ Stability :=
  physical_reduction (near_rigidity_of_mass he hm) fun _ hs => first_bounds_of_compensation hc hs

end PeriodicFronts
