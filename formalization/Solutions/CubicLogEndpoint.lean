module
public import Solutions.CubicLogDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removal of the singular endpoint in the cumulative upper bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

theorem envelope_root (ht : 0 ≤ t) : envelope t ≤ √t := by
  have hv := bend_nn t
  have ha : bend t / (1+bend t) ≤ bend t :=
    div_le_self hv (le_add_of_nonneg_right hv)
  have hb : bend t ≤ √t := mul_le_of_le_one_left (Real.sqrt_nonneg t) (by norm_num)
  unfold envelope
  linarith only [ha,hb,ht,Real.sqrt_nonneg t]

theorem weight_root_zero :
    Tendsto (fun t => logWeight t * √t) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => log t * √t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hr : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := ((hr.const_mul (log 2)).sub hs).div_const 2
  rw [mul_zero,sub_zero,zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [logWeight,Real.log_div (by norm_num) hp.ne']
  ring

theorem correction_cont : Continuous correction := by
  have hb : Continuous bend := continuous_const.mul Real.continuous_sqrt
  have hl : Continuous (fun t => log (1+bend t)) :=
    (continuous_const.add hb).log (fun t => (add_pos_of_pos_of_nonneg one_pos (bend_nn t)).ne')
  exact (continuous_const.mul hl).sub ((continuous_const.mul continuous_id').div_const _)

@[simp] theorem cumulative_zero (w : ℝ → ℝ) : cumulative w 0 = 0 := by
  simp [cumulative,correction,bend]

theorem Cut.cumulative_start (h : Cut w c) :
    ContinuousWithinAt (cumulative w) (Ioi 0) 0 := by
  have hh : Tendsto (fun t => logWeight t * (W w 0 - W w t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ weight_root_zero
    · filter_upwards [Ioo_mem_nhdsGT h.in_unit.1] with t ht
      exact mul_nonneg (logWeight_nn ⟨ht.1,ht.2.trans h.in_unit.2⟩)
        (sub_nonneg.mpr (h.before ⟨le_rfl,h.mem.1⟩ (Ioo_subset_Icc_self ht) ht.1.le))
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
      exact mul_le_mul_of_nonneg_left
        ((decrement_le h.speed (Ioo_subset_Icc_self ht)).trans (envelope_root ht.1.le))
        (logWeight_nn ht)
  have hu := hh.add ((correction_cont.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [zero_add] at hu
  unfold ContinuousWithinAt
  rw [cumulative_zero]
  have ha : correction 0 = 0 := by simp [correction,bend]
  rw [ha] at hu
  exact hu

theorem Cut.cumulative_cont (h : Cut w c) : ContinuousOn (cumulative w) (Icc 0 c) := by
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    exact (continuousWithinAt_Ioi_iff_Ici.mp h.cumulative_start).mono Icc_subset_Ici_self
  have hl : ContinuousAt logWeight t := (deriv_logWeight hp).continuousAt
  have hw := (W_cont h.speed).mono (Icc_subset_Icc le_rfl h.mem.2) t ht
  exact (hl.continuousWithinAt.mul (continuousWithinAt_const.sub hw)).add
    correction_cont.continuousWithinAt

end Cubic

end PeriodicFronts
