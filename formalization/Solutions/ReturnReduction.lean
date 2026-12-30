module
public import Solutions.GlobalChart
public import Solutions.PhysicalBox
public import Solutions.Nonoscillatory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction to the two quantitative estimates at the constructed section
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem ReturnEstimates.low_classification (h : ReturnEstimates d) (hs : floorS d < sLow) :
    ClassificationAt d := by
  refine h.classification hs ⟨1,1,one_pos,one_pos,?_⟩
  exact fun _ _ _ hε hη => FieldCone.physical_transverse hε hη d

theorem return_reduction (h : ∀ d : ℝ, floorS d < sLow → ReturnEstimates d) :
    Classification ∧ Stability := by
  refine ⟨classification_low_floor_iff.mpr ?_,?_⟩
  · exact fun d hs => (h d hs).low_classification hs
  exact fun d hs => (h d hs).stability hs

end PeriodicFronts
