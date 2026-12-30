module
public import Solutions.ShiftDeterminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds for all three residual terms of the common ratio identity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw

theorem term_upper (hp : 0 < p) :
    term d f w p 1 ≤ (1-CutCost.widthEnd d f w p/2) * (52191/100000 * Sweep.reach f) :=
  CutCost.full_upper (CutCost.end_mem hn hf hw hp) (extended_space hf hw hp)
    (fun _ hx => (extended_bounds hf hw hp hx).2)

theorem det_bounds (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    det d f w p u v ∈ Icc (-v) u := by
  have ht := term_nonneg hn hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)
  have hr := reserve_pos hn hf hw hp
  rw [mem_Icc,det,le_div_iff₀ (end_price_pos hn hf hw hp),
    div_le_iff₀ (end_price_pos hn hf hw hp),
    show endPrice d f w p = term d f w p 1 + reserve d f w p from rfl]
  exact ⟨by linarith only [mul_nonneg hr.le (add_nonneg hu hv)],
    by linarith only [mul_nonneg ht (add_nonneg hu hv)]⟩

include hr

theorem residue_abs (hp : 0 < p) :
    |residue d f w p| ≤ (1-CutCost.widthEnd d f w p/2) *
      (remainderCap f * (TrialFlow.trial d f w).Ni) / endPrice d f w p := by
  rw [residue,abs_div,abs_of_pos (end_price_pos hn hf hw hp)]
  exact div_le_div_of_nonneg_right (reduced_one hn hf hw hr hp) (end_price_pos hn hf hw hp).le

theorem local_error_abs (hx : x ∈ levels) :
    |localError d f w x| ≤ |dev f w x| * (remainderCap f * (TrialFlow.trial d f w).Ni) := by
  have hd := reach_pos hf
  have he : dev f w x * slope f w * secOffset f w x =
      dev f w x * high f w * takeUp f w x (CenterLaw.base f w) (press f w x) := by
    rw [slope,secOffset]
    field_simp
  rw [localError,he]
  exact direct_error hn hf hw hr hx

theorem remote_error_abs (hy : y ∈ Ico (f.z sLow) 1) :
    |remoteError d f w y| ≤ CutCost.envelope d f w y *
      (remainderCap f * (TrialFlow.trial d f w).Ni) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  refine (reduced_change hn hf hw hr hy).trans (mul_le_mul_of_nonneg_right
    (CutCost.change_cost hn hf hw hp (Ico_subset_Icc_self hy))
    (mul_nonneg ?_ (TraceCost.Ni_nonneg d f w)))
  unfold remainderCap
  exact le_min (by norm_num) (by positivity)

end ShiftMode

end PeriodicFronts
