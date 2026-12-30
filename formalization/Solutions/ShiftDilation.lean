module
public import Solutions.CenterSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact response when all observed displacements are rescaled together
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem form_disp : form w (disp f) = -time f w := by
  have he := avg_form (H := fun _ => 1) hf hw (disp_cont hf)
    continuousOn_const (fun _ hs => by rw [mul_one]; exact disp_deriv hf hs)
  rw [avg_const hf hw,one_mul] at he
  exact (neg_eq_iff_eq_neg.mp he.symm)

theorem form_recip (hv : 0 < v) : form w (recip f 1 v) = sqMean f w 1 v * time f w := by
  have he := action_scale hf hw hv (fun _ => 1)
  simp only [mul_one] at he
  rw [form_sub hw (recip_cont hf zero_le_one hv) continuousOn_const,form_const hw,
    sub_zero,action_one hf hw hv,weight_drop hf hw hv] at he
  exact he

omit hw in
theorem shift_algebra (hv : 0 < v) (hs : s ∈ band) (a : ℝ) :
    (recip f 1 v s - a)*disp f s = (1 - v*recip f 1 v s) - a*disp f s := by
  have hd := trial_den hf hv hs
  rw [recip,one_mul]
  field_simp
  ring

theorem dilation_form (hv : 0 < v) :
    drop f v * action f w v (disp f) = (mean f w 1 v - v * sqMean f w 1 v) * time f w := by
  rw [← action_scale hf hw hv]
  have hc : ContinuousOn (fun s => v*recip f 1 v s) band :=
    continuousOn_const.mul (recip_cont hf zero_le_one hv)
  have hj : ContinuousOn (fun s => 1-v*recip f 1 v s) band := continuousOn_const.sub hc
  have hg : ContinuousOn (fun s => mean f w 1 v * disp f s) band :=
    continuousOn_const.mul (disp_cont hf)
  have he := form_congr w (F := fun s => (recip f 1 v s - mean f w 1 v) * disp f s)
    (H := fun s => (1-v*recip f 1 v s) - mean f w 1 v * disp f s)
    (fun _ hs => shift_algebra hf hv hs _)
  rw [he,form_sub hw hj hg,
    form_sub hw continuousOn_const hc,form_const hw,form_scale,form_scale,
    form_disp hf hw,form_recip hf hw hv]
  ring

def dilation (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  action f w (velocity f w x p) (disp f) / weight f w (velocity f w x p)

theorem dilation_eq (hx : x ∈ levels) (hp : 0 < p) :
    dilation f w p x =
      p*(B x*(f.travel w/width))/normSq f w p x - velocity f w x p := by
  have hv := velocity_pos hf hw (levels_open hx) hp
  have he := dilation_form hf hw hv
  rw [mean_velocity hf hw (levels_open hx) hp,sub_mul,mul_assoc (velocity _ _ _ _),
    ← weight_drop hf hw hv] at he
  rw [dilation,← mul_div_mul_left _ _ (drop_pos hf hv).ne',he,weight_drop hf hw hv,
    ← velocity_norm hf hw]
  have hd := mul_pos (drop_pos hf hv) (weight_pos hf hw hv)
  rw [weight_drop hf hw hv] at hd
  rw [sub_div,mul_div_cancel_right₀ _ hd.ne',mul_assoc p]
  rfl

end ShiftMode

end PeriodicFronts
