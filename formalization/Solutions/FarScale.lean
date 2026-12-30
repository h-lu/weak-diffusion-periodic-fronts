module
public import Solutions.FarConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior harmonic average and the actual stationary displacement scale
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def span (f : Shape) := f.r sHigh - f.r sLow
def length (f : Shape) := Cubic.width / B (f.z sLow)
def scale (f : Shape) (w : ℝ → ℝ) := f.mean w 0 * length f
def growth (f : Shape) (w : ℝ → ℝ) := rate (f.z sLow) (cap (scale f w))

structure Base (d : ℝ) (w : ℝ → ℝ) (f : Shape) : Prop where
  low : floorS d < sLow
  gap_le : 5/3 ≤ gap d
  speed : Speed w
  anchor : Anchor d w f

theorem span_pos (hf : f.Valid d) : 0 < span f :=
  sub_pos.mpr (hf.r_strict low_band high_band band_order)

theorem length_pos (hf : f.Valid d) : 0 < length f :=
  div_pos Cubic.width_pos (B_pos (levels_open (hf.level low_band)))

theorem span_le (hf : f.Valid d) : span f ≤ length f := by
  rw [length,le_div_iff₀ (B_pos (levels_open (hf.level low_band))),mul_comm]
  exact (hf.shift_bounds low_band high_band).1

theorem log_integral (hz : z ∈ levels) :
    IntegrableOn (fun y => 1/(1+y)) (Ico z 1) ∧
      (∫ y in Ico z 1, 1/(1+y)) = log 2 - log (1+z) := by
  have hp : 0 < 1+z := by linarith only [hz.1]
  constructor
  · have hc : ContinuousOn (fun y : ℝ => 1/(1+y)) (Icc z 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id' _))
        (fun _ hx => ne_of_gt (by linarith only [hp,hx.1]))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_comp_add_left (fun y : ℝ => 1/y),one_add_one_eq_two,
    integral_one_div_of_pos hp (by norm_num),Real.log_div (by norm_num) hp.ne']

namespace Base
variable (h : Base d w f)
include h

theorem valid : f.Valid d := h.anchor.valid
theorem mean_pos : 0 < f.mean w 0 := h.anchor.c_pos h.speed
theorem level_low : f.z sLow ∈ levels := h.valid.level low_band

theorem log_scale :
    f.mean w 0 * (sLow-floorS d) ≤ 14/10*(1-f.z sLow) := by
  let Z := f.z sLow
  let c := f.mean w 0
  have hz : Z ∈ levels := h.level_low
  have hi : Ico Z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  obtain ⟨hu,he⟩ := log_integral hz
  have hl := setIntegral_mono_on (((h.valid.vel_integrable sLow).mono_set hi).const_mul c)
    hu measurableSet_Ico (fun y hy => by
      have hp := (hi hy).1
      have hv := (h.anchor.harmonic h.low h.speed (hi hy)).1
      rw [le_div_iff₀ (by linarith only [hp] : 0 < 1+y)]
      unfold B at hv
      dsimp only [c]
      linarith only [hv])
  rw [he,integral_const_mul] at hl
  rw [h.valid.outside_eq low_band]
  change c * (2*∫ y in Ico Z 1, (1-y)*f.vel sLow y) ≤ 14/10*(1-Z)
  linarith only [hl,log_chord hz]

theorem constants : Scale (f.z sLow) (scale f w) := by
  have hc := h.mean_pos
  have hz := h.level_low
  have hp := B_pos (levels_open hz)
  have hb := sub_pos.mpr hz.2
  have hl : 0 < 1+f.z sLow := by linarith only [hz.1]
  have hg := (le_div_iff₀ Cubic.width_pos).mp h.gap_le
  refine ⟨hz,mul_pos hc (length_pos h.valid),?_,?_⟩
  · have hv := mul_le_mul_of_nonneg_left hg hc.le
    rw [scale,length,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp,Green.B_split]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith only [hv,h.log_scale]
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hc.le) hl.le
  have he := h.anchor.exterior_harmonic h.low h.speed
  rw [scale,length,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp,Green.B_split,
    sq,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hl.le
  linarith only [hv,he]

end Base

end Radial

end PeriodicFronts
