module
public import Solutions.LowerShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both endpoint estimates from the same saturated pressure bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem project_estimate (hr : Regular f w) (h : project d f w < center d f w) :
    let P := project d f w
    P*length f * ((1+f.z sLow) * JointMass.cost d f w) ≤
      room d f w P * transfer d f * (TrialFlow.trial d f w).No := by
  have hl := CutCost.project_below hf hw h (right_mem_Icc.mpr (hf.level low_band).1)
  simpa only [required,sub_self,mul_zero,add_zero] using estimate hn hf hw hr h le_rfl hl

theorem base_estimate (hr : Regular f w) (h : project d f w < center d f w) :
    let l := press f w (f.z sLow)
    l*length f * ((1+f.z sLow) * JointMass.total d f w) ≤
      room d f w l * transfer d f * (TrialFlow.trial d f w).No := by
  have hl := CutCost.project_below hf hw h (right_mem_Icc.mpr (hf.level low_band).1)
  simpa only [JointMass.total,JointMass.increment,abs_of_nonpos (sub_nonpos.mpr hl),neg_sub,
    required] using estimate hn hf hw hr h hl le_rfl

omit hn in
theorem room_bound :
    let P := project d f w
    room d f w P ≤ length f ^ 2 * (1/2+length f/4) +
      P*(1+f.z sLow)*JointMass.amount d f := by
  have hz := hf.level low_band
  have he := mul_le_mul_of_nonneg_left (mass_floor hf hw hz (project_pos hf hw))
    (add_nonneg zero_le_one hz.1)
  dsimp only
  rw [room,deficit,length,JointMass.amount]
  linarith only [he]

omit hn in
theorem room_explicit (hl : press f w (f.z sLow) ≤ project d f w) :
    let P := project d f w
    room d f w P ≤ P*(1+f.z sLow) *
      (JointMass.amount d f * (1 + length f/2 + length f^2/4)) := by
  have hp := length_pos hf
  have he := mul_le_mul_of_nonneg_left (boundary_floor hf hw hl)
    (show 0 ≤ length f * (1/2+length f/4) from by positivity)
  dsimp only
  linarith only [he,room_bound hf hw]

theorem explicit_bound (hr : Regular f w) (h : project d f w < center d f w) :
    length f * JointMass.cost d f w ≤
      JointMass.amount d f * (1 + length f/2 + length f^2/4) *
        transfer d f * (TrialFlow.trial d f w).No := by
  have hp := project_pos hf hw
  have hz := (hf.level low_band).1
  have hh := CutCost.project_below hf hw h (right_mem_Icc.mpr hz)
  have he := mul_le_mul_of_nonneg_right (room_explicit hf hw hh)
    (mul_nonneg (show 0 ≤ transfer d f from sqrt_nonneg _) (CutCost.No_nonneg d f w))
  apply le_of_mul_le_mul_left _ (show 0 < project d f w * (1+f.z sLow) from by positivity)
  linarith only [project_estimate hn hf hw hr h,he]

end LowerPrice

end PeriodicFronts
