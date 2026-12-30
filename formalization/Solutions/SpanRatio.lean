module
public import Solutions.ObservationSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform ratios from the distance remaining to the final crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Stationary

theorem log_ratio (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    log (B x/B y) ≤ 2 * (distance y - distance x) := by
  have ha : 0 < 1+x := by linarith only [hx.1]
  have hb : 0 < 1+y := by linarith only [hy.1]
  have he := Real.log_le_log ha (add_le_add_right hxy 1)
  rw [Real.log_div (B_pos (levels_open hx)).ne' (B_pos (levels_open hy)).ne',
    Green.B_split,Green.B_split,Real.log_mul (sub_pos.mpr hx.2).ne' ha.ne',
    Real.log_mul (sub_pos.mpr hy.2).ne' hb.ne',distance_log hy,distance_log hx]
  linarith only [he]

theorem log_cut : 368/1000 < log (148/100) := by
  have hc : (2:ℝ) ≤ (148/100)*(108/100)^4 := by norm_num
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) hc
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [Real.log_two_gt_d9,he,Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 108/100)]

variable (hf : f.Valid d) (hh : ShortSpan f)
include hf hh

theorem span_log (ht : t ∈ Icc (0:ℝ) 1) :
    log (B (f.z sHigh)/B (Z f t)) ≤ 6/10*(1-t) := by
  linarith only [hh t ht,log_ratio (hf.level high_band) (Z_mem hf ht) (Z_bounds hf ht).1]

theorem span_ratio (ht : t ∈ Icc (0:ℝ) 1) :
    B (f.z sHigh)/B (Z f t) ≤ 1+5/2*(1-t) := by
  let r := B (f.z sHigh)/B (Z f t)
  have hr : 0 < r := div_pos (B_pos (levels_open (hf.level high_band)))
    (B_pos (levels_open (Z_mem hf ht)))
  have hl : log r ≤ 6/10*(1-t) := span_log hf hh ht
  have hu : r ≤ 2 := (Real.log_le_log_iff hr (by norm_num)).mp
    (by linarith only [hl,ht.1,Real.log_two_gt_d9])
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at he
  have hi := mul_le_mul_of_nonneg_right he hr.le
  rw [sub_mul,inv_mul_cancel₀ hr.ne'] at hi
  change r ≤ 1+5/2*(1-t)
  linarith only [hi,mul_le_mul_of_nonneg_right hl hr.le,
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht.2),ht.2]

theorem span_last (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) (hx : x ≤ Z f t) :
    1 ≤ 148/100 * K (f.z sHigh) x := by
  have hp := B_pos (levels_open (hf.level high_band))
  have hz := Z_mem hf ht
  have hb := B_pos (levels_open hz)
  have hu : B (f.z sHigh)/B (Z f t) ≤ 148/100 :=
    (Real.log_le_log_iff (div_pos hp hb) (by norm_num)).mp
      (by linarith only [span_log hf hh ht,hl,log_cut])
  have hm : 1 ≤ K (Z f t) x := by
    rw [Green.left hz hx,le_div_iff₀ (show 0 < 1+Z f t by linarith only [hz.1])]
    linarith only [hz.2]
  have hd := Green.ratio_right (hf.level high_band) hz (Z_bounds hf ht).1 x
  have hn := nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 1).trans (hm.trans hd))
    (div_pos hp hb)
  exact (hm.trans hd).trans (mul_le_mul_of_nonneg_right hu hn)

end Reset

end PeriodicFronts
