module
public import Solutions.FarScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Control of the terminal observation stretch by the same exponential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary

theorem log_ratio (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    log (B x/B y) ≤ 2*y*(distance y - distance x) := by
  let F := fun z : ℝ => log (B z) + 2*y*distance z
  have hi : Icc x y ⊆ levels := fun z hz => ⟨hx.1.trans hz.1,hz.2.trans_lt hy.2⟩
  have hd {z : ℝ} (hz : z ∈ levels) :
      HasDerivAt F (2*(y-z)/B z) z := by
    exact (((B_deriv z).log (B_pos (levels_open hz)).ne').fun_add
      ((distance_rate hz).const_mul (2*y))).congr_deriv (by ring)
  have hm : MonotoneOn F (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hz => (hd (hi hz)).continuousAt.continuousWithinAt)
      (fun _ hz => (hd (hi (interior_subset hz))).differentiableAt.differentiableWithinAt)
    intro z hz
    have he := interior_subset hz
    rw [(hd (hi he)).deriv]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he.2)) (B_pos (levels_open (hi he))).le
  have he := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  rw [Real.log_div (B_pos (levels_open hx)).ne' (B_pos (levels_open hy)).ne']
  unfold F at he
  linarith only [he]

namespace Base
variable (h : Base d w f)
include h

theorem stretch_log :
    log (B (f.z sHigh)/B (f.z sLow)) ≤ rate (f.z sLow) (scale f w) := by
  have hh := h.valid.level high_band
  have hz := h.level_low
  have ho := h.valid.z_anti low_band high_band band_order.le
  have he := Reset.dist_segment h.anchor h.low h.speed hh hz ho
  rw [h.valid.position_change sLow sHigh hz,h.valid.crossing low_band,
    h.valid.crossing high_band] at he
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (span_le h.valid)
    h.mean_pos.le) hz.1
  unfold rate scale
  unfold span at hv
  linarith only [log_ratio hh hz ho,mul_le_mul_of_nonneg_left he hz.1,
    mul_le_mul_of_nonneg_right hv hz.1]

theorem length_shift {a : ℝ} (ha : log (B (f.z sHigh)/B (f.z sLow)) ≤ a) :
    length f ≤ exp a * span f := by
  have hp := B_pos (levels_open h.level_low)
  have hq := B_pos (levels_open (h.valid.level high_band))
  have hb := Real.exp_le_exp.mpr ha
  rw [Real.exp_log (div_pos hq hp),div_le_iff₀ hp] at hb
  rw [length,div_le_iff₀ hp]
  have hh : Cubic.width ≤ B (f.z sHigh)*span f :=
    (h.valid.shift_bounds low_band high_band).2
  linarith only [hh,mul_le_mul_of_nonneg_right hb (span_pos h.valid).le]

theorem stretch : length f ≤ 183/100 * span f := by
  have he := Reset.span_log h.valid
    (Reset.far_span h.anchor h.low h.speed h.gap_le) (left_mem_Icc.mpr zero_le_one)
  rw [Reset.Z_zero,sub_zero,mul_one] at he
  exact (h.length_shift he).trans
    (mul_le_mul_of_nonneg_right (exp_small le_rfl) (span_pos h.valid).le)

theorem stretch_exp : length f ≤ exp (growth f w) * span f := by
  apply h.length_shift
  apply h.stretch_log.trans
  unfold growth rate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cap,le_div_iff₀ h.constants.denom]
  linarith only [sq_nonneg (scale f w)]

end Base

end Radial

end PeriodicFronts
