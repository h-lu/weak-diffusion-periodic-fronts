module
public import Solutions.ResetRows
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The endpoint crossing displacement under the complementary mass condition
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

/-- The remaining distance to the final observation in the stretched coordinate. -/
def ShortSpan (f : Shape) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1,
    distance (Z f t) - distance (f.z sHigh) ≤ 3/10*(1-t)

variable (hf : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
include hf hs hw

theorem far_scale (hg : 5/3 ≤ gap d) :
    10 * f.mean w 0 * f.z sLow * (sHigh-sLow) ≤ 3 * B (f.z sLow) := by
  have hz := hf.valid.level low_band
  have hp : 0 < 1+f.z sLow := by linarith only [hz.1]
  have he := hf.exterior_harmonic hs hw
  have ht := (le_div_iff₀ Cubic.width_pos).mp hg
  unfold Cubic.width at ht
  have hi := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (hf.c_pos hw).le (mul_nonneg hz.1 hp.le))
  have hj := mul_le_mul_of_nonneg_left he hz.1
  have hk := mul_nonneg (sub_nonneg.mpr hz.2.le) (sq_nonneg (1-f.z sLow))
  apply le_of_mul_le_mul_right _ hp
  unfold B
  linarith only [hi,hj,hk]

theorem far_displacement (hg : 5/3 ≤ gap d) (ht : t ∈ Icc (0:ℝ) 1) :
    f.mean w 0 * ((f.r sHigh - f.r (level t)) * Z f t) ≤ 3/10*(1-t) := by
  have hz := hf.valid.level low_band
  have hc := hf.c_pos hw
  have hd := sub_pos.mpr (hf.valid.r_strict low_band high_band band_order)
  have hB := B_pos (levels_open hz)
  have hi := (hf.valid.shift_bounds low_band high_band).1
  have hx := (Z_bounds hf.valid ht).2
  have hv := mul_le_mul_of_nonneg_left hi (mul_nonneg hc.le hz.1)
  have hu : f.mean w 0 * ((f.r sHigh - f.r sLow)*f.z sLow) ≤ 3/10 := by
    apply le_of_mul_le_mul_right _ hB
    linarith only [hv,far_scale hf hs hw hg]
  have he := mul_le_mul (displacement hf.valid ht) hx (Z_mem hf.valid ht).1
    (mul_nonneg (sub_nonneg.mpr ht.2) hd.le)
  linarith only [mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2)]

theorem dist_segment (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    distance b - distance a ≤ f.mean w 0 *
      (f.positionAt sHigh b - f.positionAt sHigh a) := by
  have hd {x : ℝ} (hx : x ∈ levels) : HasDerivAt
      (fun y => f.mean w 0 * shapePosition f.evenSlope (f.r sHigh) y - distance y)
      (f.mean w 0 * f.vel sHigh x - 1/B x) x := by
    have he := shapePosition_deriv hf.valid.slope_cont (f.r sHigh) (levels_open hx)
    rw [f.evenSlope_eq hx] at he
    exact (he.const_mul _).fun_sub (distance_rate hx)
  have hm : MonotoneOn (fun y => f.mean w 0 * shapePosition f.evenSlope (f.r sHigh) y -
      distance y) levels := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun _ hx => (hd hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd hx').deriv]
    exact sub_nonneg.mpr (hf.above hs hw hx')
  unfold Shape.positionAt
  rw [hf.valid.position sHigh hb,hf.valid.position sHigh ha]
  linarith only [hm ha hb hab]

theorem far_span (hg : 5/3 ≤ gap d) : ShortSpan f := by
  intro t ht
  have h := hf.valid
  have hz := Z_mem h ht
  have he := dist_segment hf hs hw (h.level high_band) hz (Z_bounds h ht).1
  have hh : f.positionAt (level t) (Z f t) = |d| := h.crossing (level_mem ht)
  rw [h.position_change (level t) sHigh hz,hh,h.crossing high_band] at he
  linarith only [he,far_displacement hf hs hw hg ht]

end Reset

end PeriodicFronts
