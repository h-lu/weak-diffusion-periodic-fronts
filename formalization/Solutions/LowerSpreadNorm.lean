module
public import Solutions.LowerSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Gradient cost of the exterior mean in shifted coordinates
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

def tariff (d : ℝ) (f : Shape) (p : ℝ) := √(length f * gain d f p)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


omit hw in
theorem gain_pos (hp : 0 < p) : 0 < gain d f p :=
  div_pos (add_pos (mul_pos (reserve_pos hn hf) hp) (half_pos (length_pos hf)))
    (add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1)

theorem spread_bound (hr : Regular f w) (hp : 0 < p) :
    spread f w (shift d f) p ≤ tariff d f p * (TrialFlow.trial d f w).No := by
  have hs := shift_pos hn hf
  have hz := hf.level low_band
  have hi := (outside_int hn hf hw hr).const_mul (gain d f p)
  have h₁ : offset f w (shift d f) p (f.z sLow) = 0 := by
    rw [offset,UpperPrice.change,sub_self,mul_zero]
  have h₂ : IntegrableOn (fun x => MixedHardy.expense 0 (offset f w (shift d f) p x))
      (Ico (f.z sLow) 1) := by
    simpa only [IntegrableOn,MixedHardy.expense,zero_mul,add_zero] using
      (offset_int hf hw (shift d f) p).abs
  have h₃ : spread f w (shift d f) p ≤ ∫ x in Ico (f.z sLow) 1,
      MixedHardy.expense 0 (offset f w (shift d f) p x) := by
    simp only [MixedHardy.expense,zero_mul,add_zero,spread,le_refl]
  have h₄ := MixedHardy.joint (le_refl (0:ℝ)) hz.2 h₁
    (fun _ hx => offset_deriv hf hw hr hs.le (outer_pos hn hf hx) p)
    (slope_cont hn hf hw hr hs.le p) h₂ hi
    (fun _ hx => UpperPrice.slope_bound hn hf hw hp hx) (spread_nonneg _ _ _ _) h₃
  rw [integral_const_mul,← outside_square hn hf hw,mul_zero,zero_mul,add_zero] at h₄
  rw [tariff]
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (CutCost.No_nonneg _ _ _))
  rw [mul_pow,sq_sqrt (mul_nonneg (length_pos hf).le (gain_pos hn hf hp).le),mul_assoc]
  exact h₄

end LowerPrice

end PeriodicFronts
