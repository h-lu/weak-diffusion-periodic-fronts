module
public import Solutions.RadialMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform loss when all translated square pressures have the same sign relative to the mean
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

theorem reciprocal_gap (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ C) :
    (1/C^3)*(v-u) ≤ sqInv u - sqInv v := by
  have hv' := hu.trans_le huv
  have hc := hv'.trans_le hv
  rw [square_slope_id hv' hu]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr huv)
  have hl : 1/C^3 ≤ 1/(u*v^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [show C^3 = C*C^2 by ring]
    exact mul_le_mul (huv.trans hv) (pow_le_pow_left₀ hv'.le hv 2) (sq_nonneg _) hc.le
  apply hl.trans
  rw [squareSlope,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sq_pos_of_pos hv') (mul_pos hu hv')]

def endLoss (C : ℝ) := (1/C^3)*(Cubic.width^2/4)

theorem endLoss_pos (hc : 0 < C) : 0 < endLoss C := by
  have hw := Cubic.width_pos
  unfold endLoss
  positivity

theorem low_loss (hg : g.Valid d) (hw : Speed w) (hp : admissible g u)
    (hc : velocity g u sHigh ≤ C) (ha : sqInv (velocity g u sLow) ≤ a) :
    response g w a u ≤ -endLoss C := by
  have hm := (mono_velocity hg u).monotoneOn
  have hb := (hp.pos hg high_band).trans_le hc
  have hh : total g w (fun s => sqInv (velocity g u s)-a) ≤
      total g w (fun s => -(1/C^3)*used g s+0) := by
    refine total_le hg hw (square_cont hg hp a)
      ((continuousOn_const.mul (used_cont hg)).add continuousOn_const) ?_
    intro s hs
    have he := reciprocal_gap (hp.pos hg low_band) (hm low_band hs hs.1)
      ((hm hs high_band hs.2).trans hc)
    have hu : velocity g u s - velocity g u sLow = used g s := by
      simp [velocity,used]
    rw [hu] at he
    linarith only [ha,he]
  rw [total_shift hg hw (used_cont hg)] at hh
  unfold response endLoss
  linarith only [hh,mul_le_mul_of_nonneg_left (used_total hg hw) (show 0 ≤ 1/C^3 by positivity)]

theorem high_loss (hg : g.Valid d) (hw : Speed w) (hp : admissible g u)
    (hc : velocity g u sHigh ≤ C) (ha : a ≤ sqInv (velocity g u sHigh)) :
    endLoss C ≤ response g w a u := by
  have hm := (mono_velocity hg u).monotoneOn
  have hb := (hp.pos hg high_band).trans_le hc
  have hh : total g w (fun s => 1/C^3*rest g s+0) ≤
      total g w (fun s => sqInv (velocity g u s)-a) := by
    refine total_le hg hw ((continuousOn_const.mul (rest_cont hg)).add continuousOn_const)
      (square_cont hg hp a) ?_
    intro s hs
    have he := reciprocal_gap (hp.pos hg hs) (hm hs high_band hs.2) hc
    have hu : velocity g u sHigh - velocity g u s = rest g s := by
      simp [velocity,rest]
    rw [hu] at he
    linarith only [ha,he]
  rw [total_shift hg hw (rest_cont hg)] at hh
  unfold response endLoss
  linarith only [hh,mul_le_mul_of_nonneg_left (rest_total hg hw) (show 0 ≤ 1/C^3 by positivity)]

end Radial

end PeriodicFronts
