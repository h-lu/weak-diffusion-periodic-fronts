module
public import Solutions.ObservedSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The symmetric and antisymmetric parts of the signed bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open TrialFlow TraceCost AnchorError CenterLaw
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def bandSum (f : Shape) (w : ℝ → ℝ) := forward f w + backward f w

def bandDiff (f : Shape) (w : ℝ → ℝ) := forward f w - backward f w

def bulkCost (f : Shape) (w : ℝ → ℝ) :=
  bandDiff f w * (total f w - f.z sLow * ShiftMode.high f w) +
  bandSum f w * (radius f * gradSize f w)

theorem sum_nn (f : Shape) (w : ℝ → ℝ) : 0 ≤ bandSum f w := by
  rw [bandSum,forward,backward,upper,upper]
  have hu := grad_nonneg f w
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  linarith only [hu]

theorem band_abs (f : Shape) (w : ℝ → ℝ) :
    |bandDiff f w| + bandSum f w ≤ 2 * AnchorError.budget f w := by
  have h₁ : forward f w ≤ AnchorError.budget f w := upper_absolute _ _
  have h₂ : backward f w ≤ AnchorError.budget f w := by
    have h := upper_absolute (-ShiftMode.high f w) (gradSize f w)
    rw [AnchorError.absolute,abs_neg] at h
    exact h
  rw [bandDiff,bandSum]
  rcases le_total (backward f w) (forward f w) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₁]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [h₂]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem at_high (hr : Regular f w) :
    2 * bulk d f w (reference f w) ≤ bulkCost f w := by
  have h := bulk_signed hn hf hw hr (reference_pos hf hw)
  have hi : (∫ x in Ico 0 (f.z sLow), |drift f w (reference f w) x|) ≤
      radius f * gradSize f w := ObservedMean.absolute hf hr
  rw [bulkCost,high_eq,← neg_sub (CenterLaw.base f w) (reference f w),mul_neg,sub_neg_eq_add]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sum_nn f w)))

omit hn hw in
theorem bulk_bound (hr : Regular f w) :
    bulkCost f w ≤ 2 * AnchorError.budget f w * (radius f * gradSize f w) := by
  rw [bulkCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (band_abs f w)
    (mul_nonneg (radius_nonneg f) (grad_nonneg f w)))
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (averaged hf hr) (abs_nonneg _)))

end ObservedMean

end PeriodicFronts
