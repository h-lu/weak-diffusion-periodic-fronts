module
public import Solutions.LowerShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior point estimate after shifting the root
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow Radial Moving UpperPrice
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem shift_scaled (hx : x ∈ levels) (hp : 0 < p) (hpq : p ≤ q)
    (hl : press f w (f.z sLow) ≤ p) (hb : 0 ≤ b) :
    B x * (q*velocity f w x q - p*low f x) ≤ (4/3)*fraction (4*p/3) |offset f w b p x| := by
  have hh := press_pos hf hw hx
  have hB := (B_pos (levels_open hx)).le
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (CutCost.scaled_anti hf hw hx hp hpq)
    (le_refl (p * low f x))) hB).trans ?_
  rw [← mul_sub,← recover_low hf hw hx,mul_left_comm]
  rcases le_total p (press f w x) with h|h
  · have ht := mul_le_mul_of_nonneg_left (CutCost.velocity_secant hf hw hx hp h) hp.le
    have he : p * (1/p-1/press f w x) = fraction p (press f w x-p) := by
      rw [fraction,add_sub_cancel]
      field_simp
    rw [he] at ht
    refine ht.trans (compression hp h ((shifted hp h hb).trans ?_))
    refine le_trans ?_ (neg_le_abs _)
    rw [offset,UpperPrice.change,← mul_neg,neg_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (sqrt_le_sqrt (add_le_add_left hl b)) _) (by positivity)
  have hu := (velocity_anti hf hw (levels_open hx)).antitoneOn hh hp h
  refine (mul_nonpos_of_nonneg_of_nonpos hp.le
    (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hu))).trans ?_
  unfold fraction
  positivity

theorem shift_point (hx : x ∈ Ico (f.z sLow) 1) (hp : 0 < p) (hpq : p ≤ q)
    (hl : press f w (f.z sLow) ≤ p) (hb : 0 ≤ b) :
    (1+f.z sLow) * (q*((1-x)*velocity f w x q) - p*((1-x)*low f x)) ≤
      (4/3)*fraction (4*p/3) |offset f w b p x| := by
  have ht := shift_scaled hf hw (outer_mem hf hx) hp hpq hl hb
  have he : q*((1-x)*velocity f w x q) - p*((1-x)*low f x) =
      (1-x)*(q*velocity f w x q-p*low f x) := by ring
  rw [he,← mul_assoc,mul_comm (1+_)]
  rcases le_total 0 (q*velocity f w x q-p*low f x) with hh|hh
  · refine (mul_le_mul_of_nonneg_right ?_ hh).trans ht
    rw [Green.B_split]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) (sub_nonneg.mpr hx.2.le)
  refine (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hx.2.le)
    (add_nonneg zero_le_one (hf.level low_band).1)) hh).trans ?_
  unfold fraction
  positivity

end LowerPrice

end PeriodicFronts
