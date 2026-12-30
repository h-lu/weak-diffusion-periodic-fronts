module
public import Solutions.SpanRatio
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential and logarithmic bounds for the finite translation comparison
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

theorem log_chord (hz : z ∈ levels) :
    log 2 - log (1+z) ≤ 7/10 * (1-z) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi (0:ℝ) from zero_lt_one)
    (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num) (sub_nonneg.mpr hz.2.le) hz.1
    (show 1-z+z = 1 by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1-z)*1+z*2 = 1+z by ring,log_one] at h
  linarith only [h,mul_le_mul_of_nonneg_right
    (show log 2 ≤ 7/10 by linarith only [Real.log_two_lt_d9]) (sub_nonneg.mpr hz.2.le)]

theorem exp_small (hx : x ≤ 6/10) : exp x ≤ 183/100 := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (log 2-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel,exp_log (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he,mul_le_mul_of_nonneg_right
    (show (1093:ℝ)/1000 ≤ log 2 - x + 1 by linarith only [Real.log_two_gt_d9,hx])
      (exp_pos x).le]

theorem exp_bound (hx : x ≤ 72/100) : exp x ≤ 206/100 := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (log 2-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel,exp_log (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he,mul_le_mul_of_nonneg_right
    (show (973:ℝ)/1000 ≤ log 2 - x + 1 by linarith only [Real.log_two_gt_d9,hx])
      (exp_pos x).le]

theorem exp_segment (hx : x ≤ 72/100) (ht : t ∈ Icc (0:ℝ) 1) :
    exp (x * (1-t)) ≤ 1+106/100*(1-t) := by
  have he := convexOn_exp.2 (mem_univ x) (mem_univ 0) (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at he
  rw [mul_comm x]
  linarith only [he,mul_le_mul_of_nonneg_left (exp_bound hx) (sub_nonneg.mpr ht.2)]

theorem exp_affine (hx : x ∈ Icc (0:ℝ) (72/100)) :
    exp x ≤ 1+3/2*x := by
  have hu : 1-x/(72/100) ∈ Icc (0:ℝ) 1 := by constructor <;> linarith only [hx.1,hx.2]
  have hh := exp_segment (x := 72/100) le_rfl hu
  rw [show 72/100*(1-(1-x/(72/100))) = x by ring] at hh
  linarith only [hh,hx.1]

end Radial

end PeriodicFronts
