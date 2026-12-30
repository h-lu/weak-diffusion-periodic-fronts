module
public import Solutions.PowerHardyDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine majorants of the varying exterior width
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {e : ℝ}

def Covers (d : ℝ) (f : Shape) (w : ℝ → ℝ) (e p τ T : ℝ) : Prop :=
  ∀ x ∈ Ico (f.z sLow) 1, CutCost.outerWidth d f w x ≤ T * (1-τ*drop f w e p x)

def energy (f : Shape) (e p T : ℝ) := T / ((1+f.z sLow)*(p-e)^2)

def slope (f : Shape) (w : ℝ → ℝ) (e p x : ℝ) := -deriv (press f w) x / (p-e)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem cap (e p : ℝ) : Covers d f w e p 0 (capLength d) := by
  intro x hx
  simpa only [zero_mul,sub_zero,mul_one] using (CutCost.width_mem hn hf hw hx).2.2

theorem affine (hp : e < p) (hu : 0 ≤ u)
    (ht : UpperPrice.reserve d f*(p-e) = (1+u/2)*T*τ)
    (ht' : (1-f.z sLow)/2+UpperPrice.reserve d f*p+u^2/4 ≤ (1+u/2)*T) :
    Covers d f w e p τ T := by
  intro x hx
  have hd := (sub_pos.mpr hp).ne'
  have he := UpperPrice.outer_affine hn hf hw hx
  apply le_of_mul_le_mul_left _ (show 0 < 1+u/2 by positivity)
  rw [← mul_assoc,mul_sub,mul_one,← mul_assoc,← ht,drop,mul_assoc,
    mul_div_cancel₀ _ hd]
  linarith only [ht',he,hx.1,sq_nonneg (CutCost.outerWidth d f w x-u)]

theorem weight (hp : e < p) (h : Covers d f w e p τ T) (hx : x ∈ Ico (f.z sLow) 1) :
    ((1-x)*slope f w e p x)^2 ≤ (1-τ*drop f w e p x) *
      (energy f e p T*(TrialFlow.trial d f w).outside x) := by
  have hz := add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1
  have hd := sub_pos.mpr hp
  have h₁ := mul_le_mul_of_nonneg_right (h x hx) (outside_nonneg hn hf hw hx)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hx.1)
    (sq_nonneg ((1-x)*deriv (press f w) x))
  rw [UpperPrice.width_gradient hn hf hw hx] at h₂
  rw [slope,mul_pow,div_pow,neg_sq,energy]
  field_simp
  linarith only [h₂.trans h₁]

theorem drop_rate (hr : Regular f w) (hx : x ∈ Ico (f.z sLow) 1) (e p : ℝ) :
    HasDerivAt (drop f w e p) (slope f w e p x) x :=
  ((hr.pressure_at (outer_pos hn hf hx)).const_sub p).div_const (p-e)

omit hw in
theorem slope_cont (hr : Regular f w) (e p : ℝ) :
    ContinuousOn (slope f w e p) (Ico (f.z sLow) 1) :=
  (hr.grad_out hn hf).neg.div_const _

end PowerHardy

end PeriodicFronts
