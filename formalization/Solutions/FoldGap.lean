module
public import Solutions.SensorSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Separation on either side of the quadratic fold

Taking square roots on both sides of the sigmoid comparison avoids an
asymptotic division by the exponentially small separation of the roots.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Scalar
open Real Set
set_option autoImplicit false
variable {x y S c k : ℝ}

def foldLinear (x : ℝ) := 10 * (x + 2 / √10 - 3/50)

theorem fold_factor (x : ℝ) :
    R (-x) - sLow = (x + eL)^2 * foldLinear x := by
  have hp : 0 < √10 := by positivity
  have hs : (√10)^2 = 10 := Real.sq_sqrt (by norm_num)
  rw [fold_values.1]
  unfold R eL foldLinear
  field_simp
  ring_nf
  have hs3 : (√10)^3 = 10 * √10 := by linear_combination √10 * hs
  rw [hs,hs3]
  ring

theorem fold_bounds : -eL < 2/5 ∧ 4 < foldLinear 0 := by
  have h₁ : 3 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < √10 := by positivity
  unfold eL foldLinear
  constructor <;> field_simp <;> linarith

theorem foldLinear_le (hx : 0 ≤ x) : 4 ≤ foldLinear x := by
  have hh := fold_bounds.2
  unfold foldLinear at *
  linarith

theorem negative_R (hx : 0 ≤ x) : sLow ≤ R (-x) := by
  rw [← sub_nonneg,fold_factor]
  exact mul_nonneg (sq_nonneg _) (le_trans (by norm_num) (foldLinear_le hx))

theorem fold_sqrt (x : ℝ) :
    √(R (-x) - sLow) = |x + eL| * √(foldLinear x) := by
  rw [fold_factor,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

theorem fold_gap (hx : 0 ≤ x) (hy : x < y) (hside : -eL ≤ x ∨ y ≤ -eL) :
    y-x ≤ |√(R (-y) - sLow) - √(R (-x) - sLow)| := by
  have ha : 2 ≤ √(foldLinear x) := (Real.le_sqrt (by norm_num) (by linarith [foldLinear_le hx])).mpr
    (by linarith [foldLinear_le hx])
  have hab : √(foldLinear x) ≤ √(foldLinear y) :=
    Real.sqrt_le_sqrt (by unfold foldLinear; linarith)
  rw [fold_sqrt,fold_sqrt]
  rcases hside with h|h
  · rw [abs_of_nonneg (show 0 ≤ x+eL by linarith),
      abs_of_nonneg (show 0 ≤ y+eL by linarith)]
    refine le_trans ?_ (le_abs_self _)
    linarith only [sub_pos.mpr hy,mul_le_mul_of_nonneg_left hab (show 0 ≤ y+eL by linarith),
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hy.le)]
  rw [abs_of_nonpos (show y+eL ≤ 0 by linarith),abs_of_nonpos (show x+eL ≤ 0 by linarith)]
  refine le_trans ?_ (neg_le_abs _)
  have hb := ha.trans hab
  have h₁ := Real.sq_sqrt (show 0 ≤ foldLinear x by linarith [foldLinear_le hx])
  have h₂ := Real.sq_sqrt (show 0 ≤ foldLinear y by linarith [foldLinear_le (hx.trans hy.le)])
  have h₃ : √(foldLinear y) - √(foldLinear x) ≤ 5/2 * (y-x) := by
    have h₄ : foldLinear y - foldLinear x = 10*(y-x) := by unfold foldLinear; ring
    linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right
      (show 4 ≤ √(foldLinear y) + √(foldLinear x) by linarith) (sub_nonneg.mpr hab)]
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hy.le),
    mul_le_mul_of_nonneg_right (show -(y+eL) ≤ 2/5 by linarith [fold_bounds.1])
      (sub_nonneg.mpr hab),h₃]

theorem compressed_extrema (hS : sLow ≤ S) (hc : 0 < c) (hk : 0 ≤ k)
    (hx : 0 < x) (hx' : 5*c < x^3) (hy : x ≤ y) (hside : -eL ≤ x ∨ y ≤ -eL)
    (h₁ : R (-x) ∈ Icc (reading S c k y) (reading S c k x))
    (h₂ : R (-y) ∈ Icc (reading S c k y) (reading S c k x)) : x = y := by
  by_contra h
  have hy' := hy.lt_of_ne h
  have h₃ := fold_gap hx.le hy' hside
  have h₄ := readingRoot_lip hS hc hk hx hx' hy'
  unfold readingRoot at h₄
  apply h₄.not_ge
  refine h₃.trans ?_
  have h₅ := neg_le_abs (√(reading S c k y-sLow) - √(reading S c k x-sLow))
  rw [abs_le]
  constructor <;> linarith only [h₅,Real.sqrt_le_sqrt (sub_le_sub h₁.1 (le_refl sLow)),
    Real.sqrt_le_sqrt (sub_le_sub h₁.2 (le_refl sLow)),
    Real.sqrt_le_sqrt (sub_le_sub h₂.1 (le_refl sLow)),
    Real.sqrt_le_sqrt (sub_le_sub h₂.2 (le_refl sLow))]

end PeriodicFronts.Scalar
