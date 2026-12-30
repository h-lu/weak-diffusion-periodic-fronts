module
public import Solutions.MixedHardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# The gradient bound in the shifted square root coordinate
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

def slope (f : Shape) (w : ℝ → ℝ) (b p x : ℝ) :=
  -(√(p+b)/√(press f w x+b)*deriv (press f w) x)

def gain (d : ℝ) (f : Shape) (p : ℝ) :=
  (reserve d f * p + (1-f.z sLow)/2)/(1+f.z sLow)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw hr

theorem offset_deriv (hb : 0 ≤ b) (hx : x ∈ Ioo (0:ℝ) 1) (p : ℝ) :
    HasDerivAt (offset f w b p) (slope f w b p x) x := by
  have hh := add_pos_of_pos_of_nonneg (press_pos hf hw (Ioo_subset_Ico_self hx)) hb
  have he := ((hr.pressure_at hx).add_const b).sqrt hh.ne'
  refine ((he.const_sub (√(press f w (f.z sLow)+b))).const_mul (2*√(p+b))).congr_deriv ?_
  rw [slope]
  ring

include hn

theorem slope_cont (hb : 0 ≤ b) (p : ℝ) :
    ContinuousOn (slope f w b p) (Ico (f.z sLow) 1) := by
  have hu := (press_cont hf hw).mono (show Ico (f.z sLow) 1 ⊆ levels from
    Ico_subset_Ico_left (hf.level low_band).1)
  have hh : ∀ x ∈ Ico (f.z sLow) 1, 0 < press f w x+b := fun _ hx =>
    add_pos_of_pos_of_nonneg (press_pos hf hw (outer_mem hf hx)) hb
  exact ((continuousOn_const.div ((hu.add continuousOn_const).sqrt)
    (fun _ hx => (sqrt_pos.mpr (hh _ hx)).ne')).mul (hr.grad_out hn hf)).neg

omit hr in
theorem width_gradient (hy : y ∈ Ico (f.z sLow) 1) :
    (1+y) * ((1-y)*deriv (press f w) y)^2 =
      CutCost.outerWidth d f w y * (TrialFlow.trial d f w).outside y := by
  have hv := outer_mem hf hy
  have hp := press_pos hf hw hv
  have hh := (CutCost.width_mem hn hf hw hy).1
  have he : rim d f w y = (1-y)/CutCost.outerWidth d f w y := by
    rw [rim,factor_eq hn hf hw hp hv,span_outside hn hf hw hp (Ico_subset_Icc_self hy)]
    rfl
  change _ = _ * (rim d f w y * B y * deriv (press f w) y ^ 2)
  rw [he,Green.B_split]
  field_simp

omit hr in
theorem slope_bound (hp : 0 < p) (hy : y ∈ Ico (f.z sLow) 1) :
    ((1-y)*slope f w (shift d f) p y)^2 ≤
      gain d f p * (TrialFlow.trial d f w).outside y := by
  have hz := add_pos_of_pos_of_nonneg one_pos (hf.level low_band).1
  have hs := shift_pos hn hf
  have hh := press_pos hf hw (outer_mem hf hy)
  have hu := add_pos hh hs
  have hv := add_pos hp hs
  have h₁ := mul_le_mul_of_nonneg_right (shifted_width hn hf hw hy) (outside_nonneg hn hf hw hy)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hy.1)
    (sq_nonneg ((1-y)*deriv (press f w) y))
  rw [width_gradient hn hf hw hy] at h₂
  have h₃ := h₂.trans h₁
  rw [slope,mul_pow,neg_sq,mul_pow,div_pow,sq_sqrt hu.le,sq_sqrt hv.le,gain,
    ← reserve_shift hn hf]
  rw [add_comm (shift d f)] at h₃
  field_simp
  linarith only [h₃]

end UpperPrice

end PeriodicFronts
