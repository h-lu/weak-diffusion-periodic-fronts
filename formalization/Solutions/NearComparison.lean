module
public import Solutions.VarianceRate
public import Solutions.NearDissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Stationary uniqueness and the full linear comparison in the lower mass range
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

/-- No time extension across zero or additional decay assumption on g is needed. -/
theorem near_past {d : ℝ} {w : ℝ → ℝ} {f : Shape} (hn : Near d)
    (hw : Speed w) (hf : f.Valid d) {h g : ℝ → ℝ → ℝ} (hp : Past f w h g)
    {t y : ℝ} (ht : t ∈ Iic (0:ℝ)) (hy : y ∈ levels) : h t y = 0 := by
  obtain ⟨_,hv,_⟩ := Reset.unique_law hf hw hn
  exact hv.past_zero hp ht hy

theorem near_comparison_goal : NearComparisonGoal := by
  intro d hn w hw f hf
  exact ⟨fun _ hg => hg.unique hn.low hw hf,
    fun _ _ hp _ ht _ hy => near_past hn hw hf.valid hp ht hy⟩

theorem near_rigidity_of_mass (he : EntropyGoal) (hm : MassFormGoal) :
    NearRigidityGoal :=
  near_rigidity_of_dissipation he hm near_comparison_goal

end PeriodicFronts
