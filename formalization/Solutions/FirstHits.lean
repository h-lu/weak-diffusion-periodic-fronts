module
public import Solutions.TwinUnique
public import Solutions.ReturnReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From uniqueness of alternating trajectories to the period limit in physical variables
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d ε η : ℝ} {w : ℝ → ℝ} {f : Shape}

/-- The coincidence of physical states in the first part of ReturnEstimates. -/
def FirstHits (d : ℝ) : Prop :=
  ∀ W : Window, Small fun ε η => ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T →
    ∀ Z : ℝ → X d, Alternating W ε η Z → Φ 0 ∈ range Z

theorem first_hits_of_unique (hu : ∀ W : Window, Small fun ε η =>
    ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating W ε η Z → SameOrbit Y Z) :
    FirstHits d := by
  intro W
  refine (hu W).imp ?_
  intro ε η _ _ he Φ T hp Z hz
  obtain ⟨s,hs⟩ := he Z Φ hz hp.2.1
  exact ⟨0+s,(hs 0).symm⟩

theorem rigid_first_hits (hs : floorS d < sLow) (hw : Speed w)
    (hf : Anchor d w f) (hr : RigidLimit d w f) : FirstHits d :=
  first_hits_of_unique fun W => turn_unique_of_rigid hs hw hf hr W W

theorem far_first_hits (hs : floorS d < sLow) (hq : 5/3 ≤ gap d) : FirstHits d :=
  first_hits_of_unique fun W => far_turn_unique hs hq W W

theorem FirstHits.unique (h : FirstHits d) (hs : floorS d < sLow) :
    Small fun ε η => ∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T := by
  obtain ⟨W,hw⟩ := common_window hs
  refine (hw.and (h W)).imp ?_
  rintro ε η hε hη ⟨⟨ha,Φ,T,hp⟩,he⟩
  exact ⟨Φ,ha.unique (dynamics d hε hη) hp.1 (he Φ T hp),T,hp.2.2.1⟩

theorem FirstHits.period (h : FirstHits d) (hs : floorS d < sLow) : PeriodLimit d := by
  refine period_limit_of_class hs ((h.unique hs).imp ?_)
  rintro ε η _ _ ⟨_,hu,_⟩ _ _ hY hZ
  exact hu.classes hY hZ

theorem far_period_limit (hs : floorS d < sLow) (hq : 5/3 ≤ gap d) : PeriodLimit d :=
  (far_first_hits hs hq).period hs

theorem nonnegative_period_limit (hd : 0 ≤ d) : PeriodLimit d :=
  far_period_limit (nonnegative_gap hd).1 (nonnegative_gap hd).2

theorem periods_of_near (hn : NearRigidityGoal) (hs : floorS d < sLow) : PeriodLimit d :=
  (first_hits_of_unique fun W => turn_uniqueness_of_near hn d hs W W).period hs

end PeriodicFronts
