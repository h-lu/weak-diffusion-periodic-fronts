module
public import Solutions.ShiftComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of secants of the pressure primitive on two moving intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def diff (a x y : ℝ) := primitive a x - primitive a y

theorem diff_eq (a : ℝ) (hx : 0 < x) (hy : 0 < y) :
    diff a x y = (x-y) * sec a y x := primitive_diff _ hy hx

theorem sec_anti {x' y' : ℝ} (a : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ x') (hy' : y ≤ y') : sec a x' y' ≤ sec a x y :=
  sub_le_sub (one_div_le_one_div_of_le (mul_pos hx hy)
    (mul_le_mul hx' hy' hy.le (hx.trans_le hx').le)) le_rfl

theorem diff_upper (ha : 0 < l) (hl : l ≤ y) (h : y ≤ x) :
    diff a x y ≤ (sqInv l - a)*(x-y) := by
  have hy := ha.trans_le hl
  rw [diff_eq _ (hy.trans_le h) hy,mul_comm]
  exact mul_le_mul_of_nonneg_right ((sec_bounds a hy h).2.trans
    (sub_le_sub (weak_sq ha hl) le_rfl)) (sub_nonneg.mpr h)

theorem diff_nn (hy : 0 < y) (h : y ≤ x) (ha : a ≤ sqInv x) : 0 ≤ diff a x y := by
  rw [diff_eq _ (hy.trans_le h) hy]
  exact mul_nonneg (sub_nonneg.mpr h)
    ((sub_nonneg.mpr ha).trans (sec_bounds a hy h).1)

theorem diff_add (a x y z : ℝ) : diff a x z = diff a x y + diff a y z := by
  unfold diff
  ring

/-- A shorter earlier gap can be compared using just the sign at the
terminal pair. -/
theorem shorter (h₁ : 0 < y) (h₂ : y ≤ x) (h₃ : x ≤ u) (h₄ : y ≤ v)
    (ha : sec a v u ≤ 0) (he : x-y ≤ u-v) : diff a u v ≤ diff a x y := by
  have hx := h₁.trans_le h₂
  rw [diff_eq _ (hx.trans_le h₃) (h₁.trans_le h₄),diff_eq _ hx h₁]
  exact (mul_le_mul_of_nonpos_right he ha).trans
    (mul_le_mul_of_nonneg_left (sec_anti a h₁ hx h₄ h₃) (sub_nonneg.mpr h₂))

/-- If the earlier gap is longer, compare the increments of the two
endpoints. Only the excess length has to be charged. -/
theorem longer (h₁ : 0 < y) (h₂ : y ≤ x) (h₃ : x ≤ u) (h₄ : y ≤ v)
    (h₅ : v ≤ u) (he : u-v ≤ x-y) :
    diff a u v - diff a x y ≤ (a-sqInv v)*((x-y)-(u-v)) := by
  have hx := h₁.trans_le h₂
  have hs := sec_anti a h₁ (h₁.trans_le h₄) h₂ h₅
  have hv := (sec_bounds a h₁ h₄).1
  have hi : diff a u v - diff a x y = diff a u x - diff a v y := by unfold diff; ring
  rw [hi,diff_eq _ (hx.trans_le h₃) hx,diff_eq _ (h₁.trans_le h₄) h₁]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr he)]

theorem late_cost (h₁ : 0 < y) (h₂ : y ≤ x) (h₃ : x ≤ u) (h₄ : y ≤ v) (h₅ : v ≤ u)
    (ha : sec a v u ≤ 0) (hb : 0 ≤ b) (hc : a-sqInv v ≤ c) (hcn : 0 ≤ c)
    (he : (x-y)-(u-v) ≤ b) :
    diff a u v - diff a x y ≤ c*b := by
  rcases le_total (x-y) (u-v) with hl|hl
  · exact (sub_nonpos.mpr (shorter h₁ h₂ h₃ h₄ ha hl)).trans (mul_nonneg hcn hb)
  exact (longer h₁ h₂ h₃ h₄ h₅ hl).trans (mul_le_mul hc he (sub_nonneg.mpr hl) hcn)

theorem clip (h₁ : 0 < y)
    (h₅ : 0 < k) (h₆ : k ≤ y) (h₇ : k ≤ l) (ha : a ≤ sqInv l) :
    0 ≤ diff a x y - diff a x (max y l) ∧
      diff a x y - diff a x (max y l) ≤ diff a l k := by
  rcases le_total y l with h|h
  · rw [max_eq_right h,diff_add a x l y]
    have hi := diff_nn h₁ h ha
    have hh := diff_nn h₅ h₆ (ha.trans (weak_sq h₁ h))
    rw [diff_add a l y k]
    constructor <;> linarith only [hi,hh]
  rw [max_eq_left h,sub_self]
  exact ⟨le_rfl,diff_nn h₅ h₇ ha⟩

end Radial

end PeriodicFronts
