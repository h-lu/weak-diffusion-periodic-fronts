module
public import Solutions.TwinAssemble
public import Solutions.FarComparison
public import Solutions.TruePeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Turn uniqueness from rigidity, including the full far regime
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d : ℝ} {w : ℝ → ℝ} {f : Shape}

theorem turn_unique_of_rigid (hs : floorS d < sLow) (hw : Speed w)
    (hf : Anchor d w f) (hr : RigidLimit d w f) (W V : Window) :
    Small fun ε η => ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z →
      SameOrbit Y Z :=
  Twin.unique_of_noFamily hs (Twin.no_family (Twin.station hs hf hr) hf hw) W V

theorem far_turn_unique (hs : floorS d < sLow) (hq : 5/3 ≤ gap d) (W V : Window) :
    Small fun ε η => ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z →
      SameOrbit Y Z := by
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨f,hf⟩ := anchor_goal d hs w hw
  exact turn_unique_of_rigid hs hw hf (far_comparison_goal d hs hq w hw f hf) W V

theorem nonnegative_turn_unique (hd : 0 ≤ d) (W V : Window) :
    Small fun ε η => ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z →
      SameOrbit Y Z :=
  far_turn_unique (nonnegative_gap hd).1 (nonnegative_gap hd).2 W V

theorem turn_uniqueness_of_near (hn : NearRigidityGoal) : TurnUniquenessGoal := by
  intro d hs
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨f,hf⟩ := anchor_goal d hs w hw
  exact turn_unique_of_rigid hs hw hf (rigid_limit_of_regions hn far_comparison_goal hs hw hf)

theorem turn_uniqueness_of_dissipation (he : EntropyGoal) (hm : MassFormGoal) :
    TurnUniquenessGoal :=
  turn_uniqueness_of_near (near_rigidity_of_mass he hm)

end PeriodicFronts
