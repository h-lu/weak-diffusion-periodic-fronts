module
public import Solutions.SweepParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound on mean displacement retaining both parts of the speed variation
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

def bow (f : Shape) (s : ℝ) := disp f s * (reach f - disp f s)/2

theorem recover_frac (hf : f.Valid d) (s : ℝ) :
    frac f s * reach f = disp f s := div_mul_cancel₀ _ (reach_pos hf).ne'

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem bow_cont : ContinuousOn (bow f) band :=
  ((disp_cont hf).mul (continuousOn_const.sub (disp_cont hf))).div_const _

theorem bow_pos (hs : s ∈ band) : 0 ≤ bow f s :=
  div_nonneg (mul_nonneg (disp_nonneg hf hs)
    (sub_nonneg.mpr ((disp_inc hf).monotoneOn hs high_band hs.2))) two_pos.le

theorem bow_bound (ht : t ∈ Icc (0:ℝ) 1) :
    bow f (Cubic.level t) ≤ (reach f^2/2)*(1-t) := by
  have hd := reach_pos hf
  have hb := (disp_inc hf).monotoneOn (Cubic.level_mem ht) high_band (Cubic.level_mem ht).2
  change disp f (Cubic.level t) ≤ reach f at hb
  have he := mul_le_mul_of_nonneg_right (spread hf ht) hd.le
  rw [recover_frac hf] at he
  unfold bow
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left he hd.le]

include hw

theorem avg_form (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (hd : ∀ s ∈ Ioo sLow sHigh, HasDerivAt F (f.j s / width * H s) s) :
    avg f w H * time f w = -form w F := by
  rw [avg,time,← mul_div_assoc,div_mul_cancel₀ _ (hf.travel_pos hw).ne',total,
    ← integral_div,← by_parts (V := fun s => f.j s / width * H s) hw hF ((hf.j_cont.div_const _).mul hH) hd]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by ring

theorem avg_disp_exact :
    (avg f w (disp f) - reach f/2) * time f w = late w (bow f) - early w (bow f) := by
  let H := fun s => -1 * disp f s + reach f/2
  have hd (s : ℝ) (hs : s ∈ Ioo sLow sHigh) :
      HasDerivAt (bow f) (f.j s / width * H s) s := by
    have hu := disp_deriv hf hs
    exact (((hu.fun_mul (hu.const_sub (reach f))).div_const 2).congr_deriv (by unfold H; ring))
  have he := avg_form (H := fun s => -1 * disp f s + reach f/2) hf hw (bow_cont hf)
    ((continuousOn_const.mul (disp_cont hf)).add continuousOn_const) hd
  rw [avg_affine hf hw (disp_cont hf),split hw (bow_cont hf),
    show bow f sLow = 0 by simp [bow,disp_low],
    show bow f sHigh = 0 by simp [bow,reach]] at he
  linarith only [he]

theorem avg_disp : avg f w (disp f) ≤ 52191/100000 * reach f := by
  have hr := reach_pos hf
  have hp := time_pos hf hw
  have ha := late_upper (C := reach f^2/2) hw (bow_cont hf) (by positivity) (fun _ ht => bow_bound hf ht)
  have hl := mul_le_mul_of_nonneg_right (time_lower hf hw) hr.le
  apply le_of_mul_le_mul_right _ hp
  linarith only [ha,early_pos (fun _ hs => bow_pos hf hs) w,avg_disp_exact hf hw,hl,sq_nonneg (reach f)]

end Sweep

end PeriodicFronts
