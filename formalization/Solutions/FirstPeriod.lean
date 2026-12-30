module
public import Solutions.ReturnLimit
public import Solutions.StationaryUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import ProofInterfaces.Return

/-!
# Joint limit of actual first returns, with phase-uniform potential convergence
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem first_period_goal : FirstPeriodGoal := by
  intro d hs w hw f hf W δ hd b hb
  exact first_period_of_unique hs hw (fun _ hg => hg.unique hs hw hf) W hd hb

end PeriodicFronts
