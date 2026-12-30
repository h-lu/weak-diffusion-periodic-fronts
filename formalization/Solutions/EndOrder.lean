module
public import Solutions.EndScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The projection fixes the order of the two crossing points
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem order_above (hp : center d f w < project d f w) :
    pivot d f w ≤ f.z sLow ∧ scaledMass d ≤ content f w (project d f w) (f.z sLow) := by
  have hz := hf.level low_band
  have hc := center_pos hn hf hw
  have hq := project_pos hf hw
  have he : scaledMass d ≤ content f w (project d f w) (f.z sLow) := by
    rw [content_pos_side _ _ _ hz.1,← actual_inside hf]
    apply setIntegral_mono_on (low_short hf hz) (vel_int hf hw hq hz) measurableSet_Ico
    intro y hy
    have hj := short hz hy
    rw [← recover_low hf hw hj]
    exact (velocity_anti hf hw (levels_open hj)).antitoneOn hq (press_pos hf hw hj)
      (CutCost.project_above hf hw hp (Ico_subset_Icc_self hy))
  refine ⟨((content_inc hf hw hc).le_iff_le (levels_open (pivot_mem hn hf hw))
    (levels_open hz)).mp ?_,he⟩
  rw [pivot_content hn hf hw]
  exact he.trans (content_anti hf hw (levels_open hz) hc hq hp.le)

theorem order_below (hp : project d f w < center d f w) :
    f.z sLow ≤ pivot d f w ∧ content f w (project d f w) (f.z sLow) ≤ scaledMass d := by
  have hz := hf.level low_band
  have hc := center_pos hn hf hw
  have hq := project_pos hf hw
  have he : content f w (project d f w) (f.z sLow) ≤ scaledMass d := by
    rw [content_pos_side _ _ _ hz.1,← actual_inside hf]
    apply setIntegral_mono_on (vel_int hf hw hq hz) (low_short hf hz) measurableSet_Ico
    intro y hy
    have hj := short hz hy
    rw [← recover_low hf hw hj]
    exact (velocity_anti hf hw (levels_open hj)).antitoneOn (press_pos hf hw hj) hq
      (CutCost.project_below hf hw hp (Ico_subset_Icc_self hy))
  refine ⟨((content_inc hf hw hc).le_iff_le (levels_open hz)
    (levels_open (pivot_mem hn hf hw))).mp ?_,he⟩
  rw [pivot_content hn hf hw]
  exact (content_anti hf hw (levels_open hz) hq hc hp.le).trans he

end EndGap

end PeriodicFronts
