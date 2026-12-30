module
public import Solutions.SweepWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact response against the normalized observation measure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {F H : ℝ → ℝ}

def centeredProfile (f : Shape) (w : ℝ → ℝ) (v s : ℝ) :=
  profile f v s - share f w v
def action (f : Shape) (w : ℝ → ℝ) (v : ℝ) (F : ℝ → ℝ) :=
  form w (fun s => centeredProfile f w v s * F s)

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hv

theorem cent_cont (w : ℝ → ℝ) : ContinuousOn (centeredProfile f w v) band :=
  (profile_cont hf hv).sub continuousOn_const

include hw

theorem action_one : action f w v (fun _ => 1) = weight f w v := by
  simp only [action,centeredProfile,mul_one,form_sub hw (profile_cont hf hv) continuousOn_const,
    form_const hw,sub_zero,weight]

theorem action_sub (hc : ContinuousOn F band) (hh : ContinuousOn H band) :
    action f w v (fun s => F s - H s) = action f w v F - action f w v H := by
  simp only [action,mul_sub]
  exact form_sub hw ((cent_cont hf hv w).mul hc) ((cent_cont hf hv w).mul hh)

theorem action_const (r : ℝ) : action f w v (fun _ => r) = r * weight f w v := by
  rw [← action_one hf hw hv,action,action,← form_scale]
  simp only [one_mul,mul_one,mul_comm]

theorem action_split (hc : ContinuousOn F band) :
    action f w v F = Cubic.W w 0 * ((1-share f w v)*F sLow) +
      Cubic.W w 1 * (share f w v * F sHigh) +
      (late w (fun s => centeredProfile f w v s * F s) -
        early w (fun s => centeredProfile f w v s * F s)) := by
  rw [action,split (F := fun s => centeredProfile f w v s * F s)
    hw ((cent_cont hf hv w).mul hc),centeredProfile,profile_low hf hv,
    centeredProfile,profile_high]
  ring

theorem action_scale (F : ℝ → ℝ) :
    form w (fun s => (recip f 1 v s - mean f w 1 v) * F s) = drop f v * action f w v F := by
  rw [action,← form_scale]
  apply form_congr
  intro s _
  dsimp only
  rw [centered hf hw hv,centeredProfile,mul_assoc]

omit hv in
theorem response_action (hp : 0 < p) (hy : y ∈ levels) :
    let v := velocity f w y p
    (TrialFlow.trial d f w).response p y =
      action f w v (TrialFlow.signal f w) / weight f w v := by
  let u := velocity f w y p
  have hu := velocity_pos hf hw (levels_open hy) hp
  have ha := action_scale hf hw hu (TrialFlow.signal f w)
  rw [mean_velocity hf hw (levels_open hy) hp] at ha
  have he (s : ℝ) : recip f 1 (velocity f w y p) s = Q f w p y s := by
    rw [recip,one_mul,Q]
  simp only [he] at ha
  change form w (fun s => (Q f w p y s - p * B y) * TrialFlow.signal f w s) / normSq f w p y = _
  rw [ha,← velocity_norm hf hw]
  change drop f u * action f w u (TrialFlow.signal f w) / (sqMean f w 1 u * time f w) = _
  rw [← weight_drop hf hw hu,mul_div_mul_left _ _ (drop_pos hf hu).ne']

end Sweep

end PeriodicFronts
