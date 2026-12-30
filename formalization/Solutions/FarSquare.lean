module
public import Solutions.FarVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Square of the inverse velocity and its two endpoint distances
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def sqInv (x : ℝ) := 1/x^2
def powerAt (f : Shape) (y s : ℝ) := sqInv (f.vel s y)
def meanSq (f : Shape) (w : ℝ → ℝ) (y : ℝ) := B y^2 * f.second w y
def lowGap (f : Shape) (w : ℝ → ℝ) (y : ℝ) := powerAt f y sLow - meanSq f w y
def highGap (f : Shape) (w : ℝ → ℝ) (y : ℝ) := meanSq f w y - powerAt f y sHigh

theorem strict_sq (hx : 0 < x) (hy : x < y) : sqInv y < sqInv x :=
  one_div_lt_one_div_of_lt (sq_pos_of_pos hx) (pow_lt_pow_left₀ hy hx.le (by decide))

theorem weak_sq (hx : 0 < x) (hy : x ≤ y) : sqInv y ≤ sqInv x :=
  one_div_le_one_div_of_le (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hy 2)

variable (hf : f.Valid d)
include hf

theorem vel_band (y : ℝ) : ContinuousOn (fun s => f.vel s y) band :=
  continuousOn_const.add hf.r_cont

theorem power_band (hy : y ∈ levels) : ContinuousOn (powerAt f y) band :=
  continuousOn_const.div ((vel_band hf y).pow 2)
    (fun _ hs => (sq_pos_of_pos (hf.vel_pos hs hy)).ne')

theorem power_strict (hy : y ∈ levels) : StrictAntiOn (powerAt f y) band := by
  intro a ha b hb hab
  apply strict_sq (hf.vel_pos ha hy)
  unfold Shape.vel
  linarith only [hf.r_strict ha hb hab]

theorem power_eq (hy : y ∈ levels) (hs : s ∈ band) :
    powerAt f y s = B y^2 * (f.P s y)^2 := by
  have hv := hf.vel_pos hs hy
  have hb := B_pos (levels_open hy)
  unfold powerAt sqInv Shape.P Shape.vel
  unfold Shape.vel at hv
  field_simp

variable (hw : Speed w)
include hw

theorem total_power (hy : y ∈ levels) :
    total f w (powerAt f y) = f.travel w * meanSq f w y := by
  have ht := hf.travel_pos hw
  rw [meanSq,Shape.second,mul_left_comm,mul_div_cancel₀ _ ht.ne',← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [power_eq hf hy hs]
  ring

theorem mean_inside (hy : y ∈ levels) : 0 < lowGap f w y ∧ 0 < highGap f w y := by
  have hc := (hf.travel_cont hw).mul (power_band hf hy)
  have hp := power_strict hf hy
  have ht := hf.travel_pos hw
  constructor
  · apply sub_pos.mpr
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [← total_power hf hw hy,Shape.travel,← integral_mul_const]
    refine band_lt hc ((hf.travel_cont hw).mul continuousOn_const)
      (fun _ hs => mul_le_mul_of_nonneg_left (hp.antitoneOn low_band hs hs.1)
        (Reset.typical hf hw hs).le) ⟨sHigh,high_band,?_⟩
    exact mul_lt_mul_of_pos_left (hp low_band high_band band_order) (Reset.typical hf hw high_band)
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [← total_power hf hw hy,Shape.travel,← integral_mul_const]
  refine band_lt ((hf.travel_cont hw).mul continuousOn_const) hc
    (fun _ hs => mul_le_mul_of_nonneg_left (hp.antitoneOn hs high_band hs.2)
      (Reset.typical hf hw hs).le) ⟨sLow,low_band,?_⟩
  exact mul_lt_mul_of_pos_left (hp low_band high_band band_order) (Reset.typical hf hw low_band)

end Radial

end PeriodicFronts
