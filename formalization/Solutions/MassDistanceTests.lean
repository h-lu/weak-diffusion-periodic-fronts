module
public import Solutions.MassDistanceEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial pressure tests including the interior mismatch
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem center_bounds :
    let c := center d f w
    let y := pivot d f w
    distance y - c*scaledMass d ∈
      Icc (below (c*Sweep.reach f) y) (above (c*Sweep.reach f) y) := by
  have he := whole hf hw (pivot_mem hn hf hw) (center_pos hn hf hw)
  rwa [defect,pivot_content hn hf hw] at he

theorem high_identity (h : center d f w < project d f w) :
    let p := project d f w
    let z := f.z sLow
    distance z = p*scaledMass d + mismatch d f w + defect f w p z := by
  dsimp only
  rw [defect,mismatch,abs_of_nonneg (sub_nonneg.mpr (order_above hn hf hw h).2)]
  ring

theorem low_identity (h : project d f w < center d f w) :
    let p := project d f w
    let z := f.z sLow
    distance z + mismatch d f w = p*scaledMass d + defect f w p z := by
  dsimp only
  rw [defect,mismatch,abs_of_nonpos (sub_nonpos.mpr (order_below hn hf hw h).2)]
  ring

theorem high_test (h : center d f w < project d f w)
    (hx : x ∈ levels) (hz : x ≤ f.z sLow)
    (hs : 0 < s) (hp : s ≤ project d f w * Sweep.reach f) :
    project d f w * scaledMass d + mismatch d f w + below s x ≤ distance (f.z sLow) := by
  rw [high_identity hn hf hw h]
  exact add_le_add le_rfl (compare_below hf hw hx (hf.level low_band) hz hs hp)

theorem low_test (h : project d f w < center d f w)
    (hy : y ∈ levels) (hz : f.z sLow ≤ y) (hp : project d f w * Sweep.reach f ≤ s) :
    distance (f.z sLow) + mismatch d f w ≤ project d f w * scaledMass d + above s y := by
  rw [low_identity hn hf hw h]
  exact add_le_add le_rfl (compare_above hf hw (hf.level low_band) hy hz (project_pos hf hw) hp)

theorem low_remainder (h : project d f w < center d f w)
    (hx : x ∈ levels) (hz : x ≤ f.z sLow) :
    distance (f.z sLow) + mismatch d f w ≤
      distance x + project d f w * (scaledMass d + (f.z sLow-x)*tariff f) := by
  rw [low_identity hn hf hw h]
  linarith only [remainder hf hw hx (hf.level low_band) hz (project_pos hf hw)]

end MassDistance

end PeriodicFronts
