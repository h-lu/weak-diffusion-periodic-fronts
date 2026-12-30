module
public import Solutions.EndDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Derivative of the offset and comparison with exterior dissipation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def slope (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  -(damp p (press f w x) * deriv (press f w) x)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem offset_deriv (hr : Regular f w) (hp : 0 < p) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (offset f w p) (slope f w p x) x := by
  have ha := add_pos hp (press_pos hf hw (Ioo_subset_Ico_self hx))
  have he := (hasDerivAt_const x (p^2)).div ((hr.pressure_at hx).const_add p) ha.ne'
  refine (he.sub_const (tilt p (press f w (f.z sLow)))).congr_deriv ?_
  simp only [slope,damp,div_pow]
  ring

theorem slope_le (hp : 0 < p) (hx : x ∈ levels) :
    |slope f w p x| ≤ |deriv (press f w) x| := by
  have hh := damp_bounds hp (press_pos hf hw hx)
  rw [slope,abs_neg,abs_mul,abs_of_nonneg hh.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hh.2

variable (hn : Near d)
include hn

theorem slope_cont (hr : Regular f w) (hp : 0 < p) :
    ContinuousOn (slope f w p) (Ico (f.z sLow) 1) := by
  have hc : ContinuousOn (fun x => p / (p+press f w x)) levels :=
    continuousOn_const.div (continuousOn_const.add (press_cont hf hw))
      (fun _ hx => (add_pos hp (press_pos hf hw hx)).ne')
  exact ((((hc.pow 2).mono (fun _ hx => outer_mem hf hx)).mul (hr.grad_out hn hf))).neg

theorem outside_width (hy : y ∈ Ico (f.z sLow) 1) :
    ((1-y)*deriv (press f w) y)^2 ≤
      (TrialFlow.trial d f w).W y (press f w y) * (TrialFlow.trial d f w).outside y := by
  have hv := outer_mem hf hy
  have hp := press_pos hf hw hv
  have hh := (W_bounds hn hf hw hp (Ico_subset_Icc_self hy)).1
  change _ ≤ _ * (rim d f w y * B y * deriv (press f w) y ^ 2)
  rw [rim,factor_eq hn hf hw hp hv,span_outside hn hf hw hp (Ico_subset_Icc_self hy),
    ← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hh.ne',mul_pow,sq (1-y)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Green.B_lower hv)
    (sub_nonneg.mpr hy.2.le)) (sq_nonneg _)

theorem slope_bound (hg : gap d ≤ 1/2) (hp : 0 < p)
    (hs : 1-f.z sLow ≤ 4*p*gap d) (hy : y ∈ Ico (f.z sLow) 1) :
    ((1-y)*slope f w p y)^2 ≤ 80*p*gap d * (TrialFlow.trial d f w).outside y := by
  have ht := press_pos hf hw (outer_mem hf hy)
  have he := damped_width hn hf hw hg hp hs ht (Ico_subset_Icc_self hy)
  rw [slope,mul_neg,neg_sq,mul_left_comm,mul_pow]
  exact (mul_le_mul_of_nonneg_left (outside_width hf hw hn hy) (sq_nonneg _)).trans
    (by
      rw [← mul_assoc,mul_comm (_^2)]
      exact mul_le_mul_of_nonneg_right he (outside_nonneg hn hf hw hy))

end EndGap

end PeriodicFronts
