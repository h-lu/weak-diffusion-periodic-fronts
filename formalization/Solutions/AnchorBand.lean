module
public import Solutions.AnchorActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine bounds that are preserved under positive averages of the responses
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def upper (A H : ℝ) :=
  max (543/1000*A + 232356/1000000*H) (-(1/5)*A + 3126/10000*H)

def absolute (A H : ℝ) :=
  max (543/1000*|A| + 232356/1000000*H) (1/5*|A| + 3126/10000*H)

def budget (f : Shape) (w : ℝ → ℝ) :=
  absolute (ShiftMode.high f w) (gradSize f w)

theorem affine_upper (ha : a ∈ Icc (-(1/5:ℝ)) (543/1000)) (p C : ℝ) :
    a*p + (291/1000 - 108/1000*a)*C ≤ upper p C := by
  rcases le_total (108/1000*C) p with ht|ht
  · apply le_max_of_le_left
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ht)]
  apply le_max_of_le_right
  linarith only [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ht)]

theorem upper_absolute (p C : ℝ) : upper p C ≤ absolute p C :=
  max_le_max (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self p) (by norm_num)) le_rfl)
    (add_le_add (by linarith only [neg_le_abs p]) le_rfl)

theorem Fits.signed (h : Fits f w a r) :
    -upper (-ShiftMode.high f w) (gradSize f w) ≤ r ∧
      r ≤ upper (ShiftMode.high f w) (gradSize f w) := by
  have he := abs_le.mp (h.2.trans (mul_le_mul_of_nonneg_right
    (min_le_of_right_le (min_le_left _ _)) (grad_nonneg f w)))
  exact ⟨by linarith only [he.1,affine_upper h.1 (-ShiftMode.high f w) (gradSize f w)],
    by linarith only [he.2,affine_upper h.1 (ShiftMode.high f w) (gradSize f w)]⟩

theorem Fits.abs (h : Fits f w a r) : |r| ≤ budget f w := by
  have hl := upper_absolute (-ShiftMode.high f w) (gradSize f w)
  rw [absolute,abs_neg] at hl
  exact abs_le.mpr ⟨(neg_le_neg hl).trans h.signed.1,h.signed.2.trans (upper_absolute _ _)⟩

theorem budget_pos (f : Shape) (w : ℝ → ℝ) : 0 ≤ budget f w := by
  have hh := grad_nonneg f w
  unfold budget absolute
  exact le_max_of_le_left (by positivity)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem response_abs (hp : 0 < p) (hx : x ∈ levels) :
    |TrialFlow.response f w p x| ≤ budget f w := by
  rw [← response_eq hf hw hx hp]
  exact (response_fits hn hf hw hr hp hx).abs

theorem direct_abs (hx : x ∈ levels) :
    |CenterLaw.direct d f w x| ≤ |dev f w x| * budget f w := by
  obtain ⟨p,_,hp,he⟩ := CenterLaw.direct_secant hf hw hx
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (response_fits hn hf hw hr hp hx).abs (abs_nonneg _)

end AnchorError

end PeriodicFronts
