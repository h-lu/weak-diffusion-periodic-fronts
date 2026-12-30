module
public import Solutions.SweepRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized pressure as a uniform logarithm with two signed corrections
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

def ell (f : Shape) (v : ℝ) := log (v+reach f) - log v
def gain (f : Shape) (w : ℝ → ℝ) (v : ℝ) := mean f w 1 v * reach f
def extra (f : Shape) (v s : ℝ) :=
  log (v + disp f s) - log v - (ell f v/reach f) * disp f s

theorem extra_low (f : Shape) (v : ℝ) : extra f v sLow = 0 := by simp [extra,disp_low]

variable (hf : f.Valid d)
include hf

theorem extra_high (v : ℝ) : extra f v sHigh = 0 := by
  change ell f v - ell f v/reach f * reach f = 0
  rw [div_mul_cancel₀ _ (reach_pos hf).ne',sub_self]

theorem extra_cont (hv : 0 < v) : ContinuousOn (extra f v) band :=
  (((continuousOn_const.add (disp_cont hf)).log
    (fun _ hs => (trial_den hf hv hs).ne')).sub continuousOn_const).sub
      (continuousOn_const.mul (disp_cont hf))

theorem ell_pos (hv : 0 < v) : 0 < ell f v :=
  sub_pos.mpr (Real.log_lt_log hv (lt_add_of_pos_right _ (reach_pos hf)))

theorem exp_ell (hv : 0 < v) : exp (ell f v) = (v+reach f)/v := by
  rw [ell,exp_sub,exp_log (add_pos hv (reach_pos hf)),exp_log hv]

theorem extra_eq (hv : 0 < v) (hs : s ∈ band) : extra f v s = bias (frac f s) (ell f v) := by
  have hd := reach_pos hf
  have he : blend (frac f s) (ell f v) = (v + disp f s)/v := by
    rw [blend,exp_ell hf hv,frac]
    field_simp
    ring
  rw [bias,he,log_div (trial_den hf hv hs).ne' hv.ne',extra,frac]
  ring

theorem extra_pos (hv : 0 < v) (hs : s ∈ band) : 0 ≤ extra f v s := by
  rw [extra_eq hf hv hs]
  exact bias_nonneg (frac_mem hf hs) (ell_pos hf hv).le

theorem extra_linear (hv : 0 < v) (ht : t ∈ Icc (0:ℝ) 1) :
    extra f v (Cubic.level t) ≤ ell f v*(1-t) := by
  rw [extra_eq hf hv (Cubic.level_mem ht),mul_comm]
  exact (bias_linear (frac_mem hf (Cubic.level_mem ht)) (ell_pos hf hv).le).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (spread hf ht) _) (ell_pos hf hv).le)

theorem extra_quad (hv : 0 < v) (hs : s ∈ band) : extra f v s ≤ ell f v^2/8 := by
  rw [extra_eq hf hv hs]
  exact bias_quad (frac_mem hf hs) (ell_pos hf hv).le

theorem gain_exact (hw : Speed w) (hv : 0 < v) :
    (gain f w v - ell f v) * time f w =
      (early w (extra f v) - late w (extra f v)) * reach f := by
  have hc := recip_cont hf zero_le_one hv
  have he := avg_form (H := fun s => 1 * recip f 1 v s + -(ell f v/reach f))
    hf hw (extra_cont hf hv) ((continuousOn_const.mul hc).add continuousOn_const)
    (fun s hs => ?_)
  · rw [avg_affine hf hw hc,one_mul,split hw (extra_cont hf hv),extra_low,extra_high hf] at he
    unfold gain mean
    have hh := congrArg (· * reach f) he
    have hr := div_mul_cancel₀ (ell f v) (reach_pos hf).ne'
    linarith only [hh,congrArg (· * time f w) hr]
  have hd := disp_deriv hf hs
  refine (((((hd.const_add v).log (trial_den hf hv (Ioo_subset_Icc_self hs)).ne').sub_const
    (log v)).fun_sub (hd.const_mul _))).congr_deriv ?_
  rw [recip,one_mul]
  ring

end Sweep

end PeriodicFronts
