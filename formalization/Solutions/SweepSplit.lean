module
public import Solutions.SweepAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The upper-end cancellation and the positive and negative response parts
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

def good (f : Shape) (w : ℝ → ℝ) (v s : ℝ) := max (share f w v - profile f v s) 0
def bad (f : Shape) (w : ℝ → ℝ) (v s : ℝ) := max (profile f v s - share f w v) 0
def front (f : Shape) (w : ℝ → ℝ) (v c : ℝ) (F : ℝ → ℝ) :=
  Cubic.W w c * share f w v * F sHigh +
    late w (fun s => profile f v s * F s) + early w (fun s => good f w v s * F s)
def back (f : Shape) (w : ℝ → ℝ) (v : ℝ) (F : ℝ → ℝ) :=
  early w (fun s => bad f w v s * F s)
def localGap (w : ℝ → ℝ) (F : ℝ → ℝ) :=
  late w (fun s => F sHigh - F s)

variable (hf : f.Valid d) (hv : 0 < v)
include hf hv

theorem good_cont (w : ℝ → ℝ) : ContinuousOn (good f w v) band :=
  (continuousOn_const.sub (profile_cont hf hv)).sup continuousOn_const

theorem bad_cont (w : ℝ → ℝ) : ContinuousOn (bad f w v) band :=
  ((profile_cont hf hv).sub continuousOn_const).sup continuousOn_const

omit hf hv in
theorem good_bad (f : Shape) (w : ℝ → ℝ) (v s : ℝ) :
    good f w v s - bad f w v s = -centeredProfile f w v s := by
  unfold good bad centeredProfile
  rcases le_total (profile f v s) (share f w v) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem front_back (hw : Speed w) (hF : ContinuousOn F band) :
    early w (fun s => good f w v s * F s) - back f w v F =
      -early w (fun s => centeredProfile f w v s * F s) := by
  rw [back,early,early,early,← intervalIntegral.integral_sub
    (early_int (F := fun s => good f w v s * F s) hw ((good_cont hf hv w).mul hF)) (early_int (F := fun s => bad f w v s * F s) hw ((bad_cont hf hv w).mul hF)),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← sub_mul,← sub_mul,good_bad]
  ring

omit hf hv in
theorem late_scaled (w F : ℝ → ℝ) (a : ℝ) :
    late w (fun s => a*F s) = a * late w F := by
  unfold late
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_assoc _ _ _

omit hf hv in
theorem late_sub (hw : Speed w) (hF : ContinuousOn F band) (hH : ContinuousOn H band) :
    late w (fun s => F s-H s) = late w F - late w H := by
  unfold late
  rw [← intervalIntegral.integral_sub (late_int hw hF) (late_int hw hH)]
  apply intervalIntegral.integral_congr
  intro t _
  exact sub_mul _ _ _

omit hf hv in
theorem localGap_eq (hc : Cubic.Cut w c) (hF : ContinuousOn F band) :
    localGap w F = F sHigh * (Cubic.W w 1 - Cubic.W w c) - late w F := by
  rw [localGap,late_sub hc.speed continuousOn_const hF,late,intervalIntegral.integral_const_mul,
    hc.mass_plus]

end Sweep

end PeriodicFronts
