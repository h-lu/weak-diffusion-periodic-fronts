module
public import Solutions.CubicLogMoment
public import Solutions.GreenKernel
public import Solutions.MassCover
public import Solutions.CrossingRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite differences of the observation at the two folds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

def Z (f : Shape) (t : ℝ) := f.z (level t)

@[simp] theorem Z_zero (f : Shape) : Z f 0 = f.z sLow := by simp [Z]
@[simp] theorem Z_one (f : Shape) : Z f 1 = f.z sHigh := by simp [Z]

theorem near_size (hn : Near d) : d < 0 ∧ |d| ≤ 45/100 * Cubic.width := by
  have hf : sLow - floorS d ≤ 5/3 * Cubic.width :=
    (div_le_iff₀ Cubic.width_pos).mp hn.2
  have hp : 0 < floorS d := by
    rw [fold_values.1,Stationary.two_inv_root] at hf
    linarith only [hf,inv_bounds.2,Cubic.width_bounds.2]
  have hd : d < 0 := by
    by_contra! hu
    rw [floorS,max_eq_right (neg_nonpos.mpr hu),mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨hd,?_⟩
  have hh := hn.low
  rw [floorS,max_eq_left (neg_nonneg.mpr hd.le)] at hh
  rw [abs_of_neg hd,Cubic.width]
  linarith only [hh,Stationary.band_sizes.2.1]

variable (hf : f.Valid d)
include hf

theorem Z_mem (ht : t ∈ Icc (0:ℝ) 1) : Z f t ∈ levels := hf.level (level_mem ht)

theorem Z_cont : ContinuousOn (Z f) (Icc 0 1) :=
  hf.1.2.2.2.2.2.1.comp (continuous_iff_continuousAt.mpr fun u =>
    (level_deriv u).continuousAt).continuousOn (fun _ ht => level_mem ht)

theorem Z_bounds (ht : t ∈ Icc (0:ℝ) 1) :
    f.z sHigh ≤ Z f t ∧ Z f t ≤ f.z sLow :=
  ⟨hf.z_anti (level_mem ht) high_band (level_mem ht).2,
   hf.z_anti low_band (level_mem ht) (level_mem ht).1⟩

/-- Compare the supporting slopes on the two adjacent subintervals at the
same observation. The formula also holds when one interval collapses. -/
theorem displacement (ht : t ∈ Icc (0:ℝ) 1) :
    f.r sHigh - f.r (level t) ≤ (1-t) * (f.r sHigh - f.r sLow) := by
  have h₁ := mul_le_mul_of_nonneg_left (hf.shift_bounds low_band (level_mem ht)).2
    (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (hf.shift_bounds (level_mem ht) high_band).1 ht.1
  have hp := B_pos (levels_open (hf.level (level_mem ht)))
  apply le_of_mul_le_mul_left _ hp
  have he : level t = sLow + t * (sHigh-sLow) := rfl
  rw [he] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- Compare both positions at the upper shift. Their separation there is
at least the full change of shift times the separation of the levels. -/
theorem crossing_difference (ht : t ∈ Icc (0:ℝ) 1) :
    Z f t - f.z sHigh ≤ (1-t) * Z f t := by
  have hz := Z_mem hf ht
  have hh := hf.level high_band
  have hm : f.positionAt sLow (f.z sHigh) ≤ f.positionAt sLow (Z f t) := by
    unfold Shape.positionAt
    rw [hf.position sLow hh,hf.position sLow hz]
    exact (hf.pos_inc low_band).monotoneOn hh hz (Z_bounds hf ht).1
  have ha : f.positionAt (level t) (Z f t) = |d| := hf.crossing (level_mem ht)
  have hb := hf.crossing high_band
  rw [hf.position_change sLow (level t) hz] at ha
  rw [hf.position_change sLow sHigh hh] at hb
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hf.r_strict low_band high_band band_order))
  linarith only [hm,ha,hb,mul_le_mul_of_nonneg_right (displacement hf ht) hz.1]

theorem crossing_scale (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) :
    t * Z f t ≤ 45/100 * B (Z f t) := by
  have hh := hf.crossing_bound (level_mem ht)
  have hb := mul_le_mul_of_nonneg_left (near_size hn).2
    (B_pos (levels_open (Z_mem hf ht))).le
  rw [show level t - sLow = t*Cubic.width by unfold level; ring] at hh
  apply le_of_mul_le_mul_right _ Cubic.width_pos
  unfold Z at hb ⊢
  linarith only [hh,hb]

theorem late_crossing (hn : Near d) (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    Z f t ≤ 66/100 := by
  have hh := (mul_le_mul_of_nonneg_right hl (Z_mem hf ht).1).trans (crossing_scale hf hn ht)
  unfold B at hh
  by_contra! he
  nlinarith only [hh,he,sq_nonneg (Z f t-66/100)]

end Reset

end PeriodicFronts
