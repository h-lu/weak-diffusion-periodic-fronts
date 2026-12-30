module
public import Solutions.UpperSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit obstruction to an exterior pressure loss of prescribed size
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def factor (f : Shape) (p t : ℝ) :=
  (1+f.z sLow)*p*t/2

def criterion (d : ℝ) (f : Shape) (w : ℝ → ℝ) (C p t : ℝ) : Prop :=
  factor f p t ^ 2 ≤
    (1-f.z sLow + 4*gamma C (shift d f) p * factor f p t) *
      (gain d f p * (TrialFlow.trial d f w).No^2)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw

theorem expense_int (C b p : ℝ) :
    IntegrableOn (fun x => MixedHardy.expense (gamma C b p) (offset f w b p x))
      (Ico (f.z sLow) 1) :=
  (offset_int hf hw b p).abs.add ((square_int hf hw b p).const_mul _)

theorem expense_total (C b p : ℝ) :
    (∫ x in Ico (f.z sLow) 1, MixedHardy.expense (gamma C b p) (offset f w b p x)) =
      (∫ x in Ico (f.z sLow) 1, |offset f w b p x|) +
      gamma C b p*(∫ x in Ico (f.z sLow) 1, offset f w b p x^2) := by
  rw [← integral_const_mul,← integral_add (offset_int hf hw b p).abs
    ((square_int hf hw b p).const_mul _)]
  rfl

include hn hr

theorem criterion_of_loss (hq : 0 < q) (hqp : q ≤ p) (hl : p ≤ press f w (f.z sLow))
    (hC : 0 < C) (ht : ∀ y ∈ levels, 1/C ≤ press f w y)
    (hu : 0 ≤ t) (he : t ≤ loss d f w p q) : criterion d f w C p t := by
  have hs := shift_pos hn hf
  have hp := hq.trans_le hqp
  have hz := hf.level low_band
  have hi := (outside_int hn hf hw hr).const_mul (gain d f p)
  have h₁ : offset f w (shift d f) p (f.z sLow) = 0 := by
    rw [offset,change,sub_self,mul_zero]
  have h₂ : 0 ≤ factor f p t :=
    div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hz.1) hp.le) hu) two_pos.le
  have h₃ : factor f p t ≤ ∫ x in Ico (f.z sLow) 1,
      MixedHardy.expense (gamma C (shift d f) p) (offset f w (shift d f) p x) := by
    rw [expense_total hf hw,factor,div_le_iff₀ two_pos,mul_comm _ (2:ℝ)]
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg (add_nonneg zero_le_one hz.1) hp.le)).trans
      (integrated hf hw hq hqp hl hs.le hC ht)
  have h₄ := MixedHardy.joint (gamma_pos hC hs.le hp).le hz.2 h₁
    (fun _ hx => offset_deriv hf hw hr hs.le (outer_pos hn hf hx) p)
    (slope_cont hn hf hw hr hs.le p) (expense_int hf hw _ _ _) hi
    (fun _ hx => slope_bound hn hf hw hp hx) h₂ h₃
  rw [integral_const_mul,← outside_square hn hf hw] at h₄
  exact h₄

end UpperPrice

end PeriodicFronts
