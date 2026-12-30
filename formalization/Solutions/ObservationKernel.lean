module
public import Solutions.DistanceCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bounds for the Green kernel at every observation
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

variable (hf : f.Valid d)
include hf

theorem Z_distance (hn : Near d) (ht : t ∈ Ioc (0:ℝ) 1) :
    distance (Z f t) ≤ arsinh ((90/100)/t)/2 := by
  have hi := Ioc_subset_Icc_self ht
  have hp := B_pos (levels_open (Z_mem hf hi))
  rw [distance_asinh (Z_mem hf hi)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.arsinh_le_arsinh,div_le_div_iff₀ hp ht.1]
  linarith only [crossing_scale hf hn hi]

theorem Z_last_distance (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    distance (Z f t) - distance (f.z sHigh) ≤ (45/100)/(387/1000)*(1-t) := by
  have hz := Z_mem hf ht
  have hb := B_pos (levels_open hz)
  refine (distance_difference (hf.level high_band) hz (Z_bounds hf ht).1).trans ?_
  rw [div_le_iff₀ hb]
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hl hz.1).trans (crossing_scale hf hn ht))
    (sub_nonneg.mpr ht.2)
  linarith only [hh,crossing_difference hf ht]

theorem clock_ratio (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    B (f.z sHigh)/B (Z f t) ≤ 1 + 5/2*(1-t) := by
  have hz := Z_mem hf ht
  have hh := hf.level high_band
  have hu := sub_nonneg.mpr (Z_bounds hf ht).1
  have hb := B_pos (levels_open hz)
  have h₁ := mul_le_mul_of_nonneg_right
    (show Z f t+f.z sHigh ≤ 2 by linarith only [hz.2,hh.2]) hu
  have h₂ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hl hz.1).trans (crossing_scale hf hn ht))
    (sub_nonneg.mpr ht.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr ht.2) hb.le
  rw [div_le_iff₀ hb]
  unfold B at h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,crossing_difference hf ht]

theorem kernel_early (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ levels) :
    K (Z f t) x ≤ 2*K (f.z sLow) x := by
  have hz := Z_mem hf ht
  have hh := hf.level low_band
  refine (Green.ratio_left hz hh hx (Z_bounds hf ht).2).trans ?_
  apply mul_le_mul_of_nonneg_right _
    ((sub_nonneg.mpr hx.2.le).trans (Green.kernel_ge hh hx))
  rw [div_le_iff₀ (show 0 < 1+Z f t by linarith only [hz.1])]
  linarith only [hh.2,hz.1]

theorem kernel_late (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t)
    (hx : x ∈ levels) :
    K (Z f t) x ≤ (1 + 5/2*(1-t))*K (f.z sHigh) x := by
  have hh := hf.level high_band
  exact (Green.ratio_right hh (Z_mem hf ht) (Z_bounds hf ht).1 x).trans
    (mul_le_mul_of_nonneg_right (clock_ratio hf hn ht hl)
      ((sub_nonneg.mpr hx.2.le).trans (Green.kernel_ge hh hx)))

theorem kernel_last_lower (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t)
    (hx : x ≤ Z f t) : 1 ≤ 148/100 * K (f.z sHigh) x := by
  have hh := hf.level high_band
  have hb := B_pos (levels_open hh)
  have hu := late_crossing hf hn ht hl
  have hm : 34/100 ≤ min (1-f.z sHigh) (1-x) :=
    le_min (by linarith only [hu,(Z_bounds hf ht).1]) (by linarith only [hx,hu])
  rw [K,← mul_div_assoc,le_div_iff₀ hb]
  linarith only [hm,B_le_one (f.z sHigh)]

theorem kernel_dom (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ levels) :
    K (Z f t) x ≤ 2/B (f.z sLow)*(1-x) := by
  have hz := Z_mem hf ht
  refine (Green.kernel_le hz x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num) (B_pos (levels_open (hf.level low_band)))
      (B_anti hz (hf.level low_band) (Z_bounds hf ht).2)) (sub_nonneg.mpr hx.2.le)

end Reset

end PeriodicFronts
