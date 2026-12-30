module
public import Solutions.SquareSecants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The terminal gain in the translated square response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

theorem sec_half (hu : 0 < u) (hv : 0 < v) (ha : sqInv v ≤ a) :
    sec a v u ≤ -(1/2)*(a-sqInv u) := by
  have he : 2*(1/(v*u)) ≤ sqInv v + sqInv u := by
    unfold sqInv
    field_simp
    linarith only [sq_nonneg (v-u)]
  unfold sec
  linarith only [he,ha]

theorem sec_short (hl : 0 < l) (hv : l ≤ v) (hu : v ≤ u)
    (hh : 8*(u-v) ≤ u-l) (hp : sqInv l - a ≤ 3*(a-sqInv u)) :
    sec a v u ≤ -(3/4)*(a-sqInv u) := by
  have hv' := hl.trans_le hv
  have hu' := hv'.trans_le hu
  have he : 16*(1/(v*u)-sqInv u) ≤ sqInv l - sqInv u := by
    have hb : 2*l^2 ≤ (u+l)*v := by
      linarith only [mul_le_mul_of_nonneg_right (hv.trans hu) hl.le,
        mul_le_mul_of_nonneg_left hv (add_pos hu' hl).le]
    unfold sqInv
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg l),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hv.trans hu))]
  unfold sec
  linarith only [he,hp]

theorem sec_forward (hu : 0 < u) (hv : u ≤ v) (a : ℝ) :
    sec a u v ≤ -(a-sqInv u) := by linarith only [(sec_bounds a hu hv).2]

/-- The normalization uses positive endpoint gaps even for very small
crossing shifts. -/
theorem end_full (hv : 0 < v) (hu : v ≤ u) (a : ℝ) :
    diff a u v ≤ -(a-sqInv v)*(u-v) := by
  rw [diff_eq _ (hv.trans_le hu) hv,mul_comm]
  exact mul_le_mul_of_nonneg_right (sec_forward hv hu a) (sub_nonneg.mpr hu)

theorem end_half (hv : 0 < v) (hu : v ≤ u) (ha : sqInv v ≤ a) :
    diff a u v ≤ -(1/2)*(a-sqInv u)*(u-v) := by
  rw [diff_eq _ (hv.trans_le hu) hv,mul_comm]
  exact mul_le_mul_of_nonneg_right (sec_half (hv.trans_le hu) hv ha) (sub_nonneg.mpr hu)

theorem end_short (hl : 0 < l) (hv : l ≤ v) (hu : v ≤ u)
    (hh : 8*(u-v) ≤ u-l) (hp : sqInv l - a ≤ 3*(a-sqInv u)) :
    diff a u v ≤ -(3/4)*(a-sqInv u)*(u-v) := by
  rw [diff_eq _ ((hl.trans_le hv).trans_le hu) (hl.trans_le hv),mul_comm]
  exact mul_le_mul_of_nonneg_right (sec_short hl hv hu hh hp) (sub_nonneg.mpr hu)

end Radial

end PeriodicFronts
