module
public import Solutions.HighObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Cast.Order.Field
/-!
# Exact values of nonnegative decimal grid points
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ}

def base : ℕ := 10^48

def val (i : ℕ) : ℝ := (i : ℝ) / base

theorem base_pos : 0 < base := Nat.pow_pos (by decide)
theorem base_real : 0 < (base:ℝ) := Nat.cast_pos.mpr base_pos

theorem nn (i : ℕ) : 0 ≤ val i := div_nonneg (Nat.cast_nonneg _) base_real.le

theorem pos (hi : 0 < i) : 0 < val i := div_pos (Nat.cast_pos.mpr hi) base_real

theorem mono (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) base_real.le

theorem strict (h : i < j) : val i < val j :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) base_real

theorem reflect (h : val i ≤ val j) : i ≤ j :=
  le_of_not_gt fun h' => (strict h').not_ge h

theorem reflect_pos (h : 0 < val i) : 0 < i :=
  Nat.pos_of_ne_zero fun he => by simp [he,val] at h

@[simp] theorem zero : val 0 = 0 := by simp [val]
@[simp] theorem one : val base = 1 := div_self base_real.ne'

@[simp] theorem add (i j : ℕ) : val (i+j) = val i + val j := by
  simp only [val,Nat.cast_add,add_div]

theorem sub (h : j ≤ i) : val (i-j) = val i - val j := by
  simp only [val,Nat.cast_sub h,sub_div]

theorem sub_le (i j : ℕ) : val i - val j ≤ val (i-j) := by
  rcases le_total j i with h|h
  · exact (sub h).ge
  exact (sub_nonpos.mpr (mono h)).trans (nn _)

theorem sub_eq (i j : ℕ) : val (i-j) = max (val i-val j) 0 := by
  rcases le_total j i with h|h
  · rw [sub h,max_eq_left (sub_nonneg.mpr (mono h))]
  rw [Nat.sub_eq_zero_of_le h,zero,max_eq_right (sub_nonpos.mpr (mono h))]

@[simp] theorem min_eq (i j : ℕ) : val (min i j) = min (val i) (val j) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,min_eq_left (mono h)]
  rw [min_eq_right h,min_eq_right (mono h)]

@[simp] theorem max_eq (i j : ℕ) : val (max i j) = max (val i) (val j) := by
  rcases le_total i j with h|h
  · rw [max_eq_right h,max_eq_right (mono h)]
  rw [max_eq_left h,max_eq_left (mono h)]

end Grid

end PeriodicFronts
