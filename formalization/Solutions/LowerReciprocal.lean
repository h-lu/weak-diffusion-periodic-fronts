module
public import Solutions.JointObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A saturating exterior bound for every pressure between the boundary and the projection
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def fraction (p t : ℝ) := t/(p+t)

theorem fraction_mono (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    fraction p a ≤ fraction p b := by
  have hb := ha.trans hab
  rw [fraction,fraction,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hab hp.le]

theorem fraction_tangent (hp : 0 < p) (ht : 0 ≤ t) :
    (p+a)^2 * fraction p t ≤ a^2 + p*t := by
  rw [fraction,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg hp.le (sq_nonneg (a-t))]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem point_scaled (hx : x ∈ levels) (hp : 0 < p) (hpq : p ≤ q)
    (hl : press f w (f.z sLow) ≤ p) :
    B x * (q*velocity f w x q - p*low f x) ≤ fraction p (CutCost.pressDist f w x) := by
  have hh := press_pos hf hw hx
  have hb := (B_pos (levels_open hx)).le
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (CutCost.scaled_anti hf hw hx hp hpq)
    (le_refl (p * low f x))) hb).trans ?_
  rw [← mul_sub,← recover_low hf hw hx,mul_left_comm]
  rcases le_total p (press f w x) with h|h
  · have ht := mul_le_mul_of_nonneg_left (CutCost.velocity_secant hf hw hx hp h) hp.le
    have he : p * (1/p-1/press f w x) = fraction p (press f w x-p) := by
      rw [fraction,add_sub_cancel]
      field_simp
    rw [he] at ht
    exact ht.trans (fraction_mono hp (sub_nonneg.mpr h)
      ((sub_le_sub_left hl _).trans (le_abs_self _)))
  have hu := (velocity_anti hf hw (levels_open hx)).antitoneOn hh hp h
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hu))).trans
      (div_nonneg (abs_nonneg _) (add_nonneg hp.le (abs_nonneg _)))

theorem point (hx : x ∈ Ico (f.z sLow) 1) (hp : 0 < p) (hpq : p ≤ q)
    (hl : press f w (f.z sLow) ≤ p) :
    (1+f.z sLow) * (q*((1-x)*velocity f w x q) - p*((1-x)*low f x)) ≤
      fraction p (CutCost.pressDist f w x) := by
  have hv := outer_mem hf hx
  have ht := point_scaled hf hw hv hp hpq hl
  have hi : 0 ≤ fraction p (CutCost.pressDist f w x) :=
    div_nonneg (abs_nonneg _) (add_nonneg hp.le (abs_nonneg _))
  have he : q*((1-x)*velocity f w x q) - p*((1-x)*low f x) =
      (1-x)*(q*velocity f w x q-p*low f x) := by ring
  rw [he,← mul_assoc,mul_comm (1+_)]
  rcases le_total 0 (q*velocity f w x q-p*low f x) with hh|hh
  · refine (mul_le_mul_of_nonneg_right ?_ hh).trans ht
    rw [Green.B_split]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) (sub_nonneg.mpr hx.2.le)
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hx.2.le)
    (add_nonneg zero_le_one (hf.level low_band).1)) hh).trans hi

end LowerPrice

end PeriodicFronts
