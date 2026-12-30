module
public import Solutions.RadialSlide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Radial drift and Laplacian of the wall
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

def jet (x : ℝ) := wall x + x*wallSlope x
def push (k x : ℝ) := jet x - allowance k
def lap (x : ℝ) := (2+4*distance x/x)/(B x)^2 - 2/x

theorem wall_slope_deriv (hx : x ∈ levels) :
    HasDerivAt wallSlope ((2+4*x*distance x)/(B x)^2) x := by
  have hb := B_pos (levels_open hx)
  refine ((((distance_rate hx).const_mul 2).div (B_deriv x) hb.ne').sub_const 1).congr_deriv ?_
  field_simp
  ring

theorem jet_deriv (hx : x ∈ radii) : HasDerivAt jet (x * lap x) x := by
  refine ((wall_deriv (inc hx)).fun_add ((hasDerivAt_id' x).fun_mul
    (wall_slope_deriv (inc hx)))).congr_deriv ?_
  have hb := B_pos (levels_open (inc hx))
  have hp := hx.1
  unfold wallSlope lap
  field_simp
  unfold B
  ring

theorem push_id (k : ℝ) (hx : x ∈ levels) :
    B x * push k x = B x * (1 + distance x^2 - 2*x - allowance k) + 2*x*distance x := by
  have hb := B_pos (levels_open hx)
  unfold push jet wall wallSlope
  field_simp
  ring

theorem push_low (k : ℝ) (hx : x ∈ levels) :
    -(1+allowance k) ≤ push k x := by
  have h := mul_nonneg hx.1 (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (distance_nonneg hx)) (B_pos (levels_open hx)).le)
  unfold push jet wall wallSlope
  linarith only [h,hx.2,sq_nonneg (distance x)]

theorem push_scaled (hk : 0 < k) (hx : x ∈ levels) :
    2*x*distance x - (1+allowance k) ≤ B x * push k x := by
  rw [push_id k hx]
  have hl : -(1+allowance k) ≤ 1 + distance x^2 - 2*x - allowance k := by
    linarith only [hx.2,sq_nonneg (distance x)]
  have hu := mul_le_mul_of_nonneg_left hl (B_pos (levels_open hx)).le
  have hm := mul_le_mul_of_nonneg_right (B_le_one x)
    (show 0 ≤ 1+allowance k by linarith only [allowance_one hk])
  linarith only [hu,hm]

theorem lap_scaled (hx : x ∈ radii) :
    B x^2 * lap x ≤ 2 + 4*distance x/x := by
  have hb := B_pos (levels_open (inc hx))
  rw [lap,mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos hb).ne']
  exact sub_le_self _ (mul_nonneg (sq_nonneg _)
    (div_nonneg (by norm_num) hx.1.le))

theorem lap_top (hx : x ∈ radii) : B x^2 * lap x ≤ 10 + 8*distance x := by
  refine (lap_scaled hx).trans ?_
  have hd := distance_nonneg (inc hx)
  rcases le_total x (1/2) with hh|hh
  · have hh' := distance_difference zero_level (inc hx) hx.1.le
    rw [distance_zero,sub_zero,sub_zero] at hh'
    have hB : 1/2 ≤ B x := by linarith only [hh,Green.B_lower (inc hx)]
    have hu : distance x ≤ 2*x := hh'.trans ((div_le_iff₀ (B_pos (levels_open (inc hx)))).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hB hx.1.le]))
    linarith only [hd,(div_le_iff₀ hx.1).mpr (show 4*distance x ≤ 8*x by linarith only [hu])]
  have hu := (div_le_iff₀ hx.1).mpr (show 4*distance x ≤ 8*distance x*x by
    linarith only [mul_le_mul_of_nonneg_left hh hd])
  linarith only [hu]

end Radial

end PeriodicFronts
