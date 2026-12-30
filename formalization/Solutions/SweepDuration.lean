module
public import Solutions.SweepLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The part of the clock supported at the upper end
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

def remain (f : Shape) (s : ℝ) := reach f - disp f s

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem remain_cont : ContinuousOn (remain f) band :=
  continuousOn_const.sub (disp_cont hf)

theorem remain_bound (ht : t ∈ Icc (0:ℝ) 1) :
    remain f (Cubic.level t) ≤ reach f*(1-t) := by
  have he := mul_le_mul_of_nonneg_right (spread hf ht) (reach_pos hf).le
  rw [recover_frac hf] at he
  rw [remain]
  linarith only [he]

theorem duration_exact (hc : Cubic.Cut w c) :
    time f w = Cubic.W w c * reach f + early w (disp f) + late w (remain f) := by
  have he := avg_form (H := fun _ => 1) hf hc.speed (disp_cont hf)
    continuousOn_const (fun _ hs => by rw [mul_one]; exact disp_deriv hf hs)
  rw [avg_const hf hc.speed,one_mul,split hc.speed (disp_cont hf),disp_low] at he
  have hi : late w (remain f) = reach f * (Cubic.W w 1 - Cubic.W w c) - late w (disp f) := by
    rw [← hc.mass_plus,late,late,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((Cubic.on_segment (Cubic.plus_int hc.speed) le_rfl le_rfl zero_le_one).const_mul _)
        (late_int hc.speed (disp_cont hf))]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [remain,sub_mul]
  rw [hi]
  unfold reach at *
  linarith only [he]

include hw

theorem late_time : late w (remain f) ≤ 23/548*time f w := by
  obtain ⟨c,hc⟩ := Cubic.exists_cut hw
  have hh := late_upper hw (remain_cont hf) (reach_pos hf).le (fun _ ht => remain_bound hf ht)
  rw [duration_exact hf hc]
  linarith only [hh,early_pos (fun _ hs => disp_nonneg hf hs) w,
    mul_le_mul_of_nonneg_right hc.positive.le (reach_pos hf).le]

theorem late_extra (hv : 0 < v) :
    late w (extra f v) * reach f ≤ ell f v * late w (remain f) := by
  rw [late,late,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((late_int hw (extra_cont hf hv)).mul_const _) ((late_int hw (remain_cont hf)).const_mul _)
    (fun t ht => ?_)
  have ha := mul_le_mul_of_nonneg_right
    (bias_linear (frac_mem hf (Cubic.level_mem ht)) (ell_pos hf hv).le) (reach_pos hf).le
  rw [← extra_eq hf hv (Cubic.level_mem ht),mul_right_comm (1-_),sub_mul,
    recover_frac hf,one_mul] at ha
  unfold remain
  linarith only [mul_le_mul_of_nonneg_right ha (Cubic.nPlus_nonneg w t)]

end Sweep

end PeriodicFronts
