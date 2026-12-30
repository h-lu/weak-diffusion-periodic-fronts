module
public import Solutions.ObservedJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior response against the high observation estimate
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem diff_bound (hy : y ∈ Ico (f.z sLow) 1) :
    |diffPrim d f w y| ≤ CutCost.envelope d f w y * AnchorError.budget f w := by
  have hx := Ico_subset_Icc_self hy
  have hp := press_pos hf hw (outer_mem hf hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (CutCost.change_cost hn hf hw hp hx)
    (AnchorError.budget_pos f w))
  change |CutCost.change d f w (press f w y) y| ≤ _
  rw [CutCost.change,CutCost.apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    CutCost.apply_primitive hf hw hp hx]
  exact CutCost.cut_difference_abs (CutCost.end_mem hn hf hw hp).1
    (CutCost.W_short hn hf hw hp hx).1 (ext_level hf hx)
    (response_space hf hw hp) (fun _ ht => AnchorError.response_abs hn hf hw hr hp ht)

theorem fourth (l : ℝ) :
    let b := TrialFlow.trial d f w
    2*l*b.fourth ≤ l^2*b.No^2 + (CutCost.tailNorm d f w * AnchorError.budget f w)^2 := by
  dsimp only
  rw [mul_pow, CutCost.norm_square hn hf hw]
  apply CutCost.fourth_pair hn hf hw (CutCost.expense_int hn hf hw) hr
  intro y hy
  rw [CutCost.expense,div_mul_cancel₀ _ (CutCost.rim_pos hn hf hw hy).ne',
    ← mul_pow,← sq_abs (diffPrim _ _ _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (diff_bound hn hf hw hr hy) 2

end ObservedMean

end PeriodicFronts
