module
public import Solutions.ShiftFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Separating the two endpoint observations from the signed interior remainder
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

def high (f : Shape) (w : ℝ → ℝ) := TrialFlow.signal f w sHigh

def rest (f : Shape) (w : ℝ → ℝ) (s : ℝ) :=
  TrialFlow.signal f w s - high f w / Sweep.reach f * disp f s

def residual (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  let v := velocity f w x p
  action f w v (rest f w) / weight f w v

theorem rest_low (f : Shape) (w : ℝ → ℝ) : rest f w sLow = 0 := by
  simp [rest,TrialFlow.signal,disp_low]

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem rest_high (w : ℝ → ℝ) : rest f w sHigh = 0 := by
  change high f w - high f w / Sweep.reach f * Sweep.reach f = 0
  rw [div_mul_cancel₀ _ (reach_pos hf).ne',sub_self]

include hw

theorem rest_cont : ContinuousOn (rest f w) band :=
  (signal_cont hf hw).sub (continuousOn_const.mul (disp_cont hf))

theorem residual_split (hx : x ∈ levels) (hp : 0 < p) :
    residual f w p x =
      let v := velocity f w x p
      let F := fun s => centeredProfile f w v s * rest f w s
      (late w F - early w F) / weight f w v := by
  have hv := velocity_pos hf hw (levels_open hx) hp
  rw [residual,action_split hf hw hv (rest_cont hf hw),rest_low,rest_high hf]
  simp only [mul_zero,zero_add]

omit hf hw in
theorem action_mul (v t : ℝ) (F : ℝ → ℝ) :
    action f w v (fun s => t*F s) = t*action f w v F := by
  rw [action,action,← form_scale]
  exact form_congr _ (fun _ _ => mul_left_comm _ _ _)

theorem residual_eq (hx : x ∈ levels) (hp : 0 < p) :
    residual f w p x = (TrialFlow.trial d f w).response p x -
      high f w/Sweep.reach f * dilation f w p x := by
  have hv := velocity_pos hf hw (levels_open hx) hp
  have he := action_sub (F := TrialFlow.signal f w) (H := fun s => high f w/Sweep.reach f * disp f s)
    hf hw hv (signal_cont hf hw) (continuousOn_const.mul (disp_cont hf))
  rw [residual,show rest f w = (fun s => TrialFlow.signal f w s - high f w / Sweep.reach f * disp f s)
    from rfl,he,action_mul,dilation,response_action hf hw hp hx]
  rw [sub_div,mul_div_assoc]

theorem residual_cont (hx : x ∈ levels) :
    ContinuousOn (fun p => residual f w p x) (Ioi (0:ℝ)) := by
  have hc : ContinuousOn (fun p => (TrialFlow.trial d f w).response p x) (Ioi 0) :=
    response_actual hf hw continuousOn_id continuousOn_const (fun _ hp => hp) (fun _ _ => hx)
  exact (hc.sub (continuousOn_const.mul (dilation_cont hf hw hx))).congr
    (fun _ hp => residual_eq hf hw hx hp)

end ShiftMode

end PeriodicFronts
