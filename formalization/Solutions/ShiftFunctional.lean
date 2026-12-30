module
public import Solutions.ShiftError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The interpolation error as a functional on admissible traces
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Stationary TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

def multiplier (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  action f w v (disp f) / weight f w v / Sweep.reach f

def errorRate (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  min (ordinary f w v) (brief f w v * √(TraceCost.span f)) / weight f w v

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
  (h : Law (f.z sLow) U T)
include hf hw hv h

theorem diff_quot :
    diff f w U v / weight f w v =
      TraceCost.response f w v U - multiplier f w v * U (f.z sHigh) := by
  have hl : interpolant f U sLow = 0 := by
    rw [interpolant,zero_frac,obs,h.last,zero_mul,sub_zero]
  have hr : interpolant f U sHigh = 0 := by
    rw [interpolant,frac_top hf,one_mul,sub_self]
  have hi : action f w v (interpolant f U) = diff f w U v := by
    rw [action_split hf hw hv (interp_cont hf h),hl,hr]
    simp only [mul_zero,zero_add]
    rfl
  have he : interpolant f U = fun s => obs f U s - (U (f.z sHigh)/Sweep.reach f)*disp f s := by
    funext s
    rw [interpolant,frac,obs,obs]
    ring
  rw [← hi,he,action_sub (H := fun s => (U (f.z sHigh)/Sweep.reach f)*disp f s)
    hf hw hv (h.obs_cont hf)
    (continuousOn_const.mul (disp_cont hf)),action_mul,TraceCost.response,multiplier]
  ring

include hn

theorem approximation :
    |TraceCost.response f w v U - multiplier f w v * U (f.z sHigh)| ≤ errorRate f w v*T := by
  rw [← diff_quot hf hw hv h,abs_div,abs_of_pos (weight_pos hf hw hv),errorRate,div_mul_eq_mul_div,
    min_mul_of_nonneg _ _ h.norm]
  exact div_le_div_of_nonneg_right
    (le_min (ordinary_diff hn hf hw hv h) (short_diff hf hw hv h)) (weight_pos hf hw hv).le

end ShiftMode

end PeriodicFronts
