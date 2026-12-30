module
public import Solutions.JointPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior pressure cost after integration by parts on the half-open interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
  (hc : ∀ y ∈ Ico (f.z sLow) 1, density f y ≤ C)
include hn hf

theorem tail_cont : ContinuousOn (tail f) (Ico (f.z sLow) 1) :=
  fun _ hx => (tail_deriv hf (outer_pos hn hf hx)).continuousAt.continuousWithinAt

include hc

omit hn in
include hw in
theorem swing_int : IntegrableOn (swing f w) (Ico (f.z sLow) 1) := by
  have hu : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left (hf.level low_band).1
  have hs : ContinuousOn (swing f w) (Ico (f.z sLow) 1) :=
    ((density_cont hf).mono hu).mul (((press_cont hf hw).mono hu).sub continuousOn_const).abs
  refine ((CutCost.dist_int hf hw).const_mul C).mono'
    (hs.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs,swing,abs_of_nonneg
    (mul_nonneg (density_pos hf (hu hx)).le (show 0 ≤ CutCost.pressDist f w x from abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hc x hx) (abs_nonneg _)

include hr

theorem pull_int : IntegrableOn (pull f w) (Ico (f.z sLow) 1) := by
  have hs : ContinuousOn (pull f w) (Ico (f.z sLow) 1) :=
    (tail_cont hn hf).mul (hr.grad_out hn hf).abs
  refine ((CutCost.endGrad_int hn hf hr).const_mul C).mono'
    (hs.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have hb := tail_bounds hf hx hc
  rw [Real.norm_eq_abs,pull,abs_of_nonneg (mul_nonneg hb.1 (abs_nonneg _)),CutCost.endGrad,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)

include hw

theorem weighted_deviation :
    (∫ x in Ico (f.z sLow) 1, swing f w x) ≤ ∫ x in Ico (f.z sLow) 1, pull f w x := by
  have hz := (hf.level low_band).2
  apply le_of_tendsto_of_tendsto (CutCost.left_int hz (swing_int hf hw hc))
    (CutCost.left_int hz (pull_int hn hf hr hc))
  filter_upwards [Ico_mem_nhdsLT hz] with x hx
  exact prefix_le hn hf hr hx

theorem total_pull (hne : project d f w ≠ center d f w) :
    total d f w ≤ 2 * ∫ x in Ico (f.z sLow) 1, pull f w x :=
  (total_bound hn hf hw hne (swing_int hf hw hc) (fun _ _ => le_rfl)).trans
    (mul_le_mul_of_nonneg_left (weighted_deviation hn hf hw hr hc) two_pos.le)

end JointMass

end PeriodicFronts
