module
public import Solutions.ShiftPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the missing part of the displacement integral at the open endpoint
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem term_cont (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (f.z sLow) 1) :
    ContinuousOn (fun e => term d f w (P e) (Y e)) S :=
  line_cont hf hw hP (W_cont hn hf hw hY hP hy hp) hY hp
    (fun _ he => (W_bounds hn hf hw (hp _ he) (hy _ he)).1) (fun _ he => ext_level hf (hy _ he))

theorem term_diff_cont : ContinuousOn (termDiff d f w) (Ico (f.z sLow) 1) := by
  have hc := (press_cont hf hw).mono (fun _ hy => outer_mem hf hy)
  have hp : ∀ y ∈ Ico (f.z sLow) 1, 0 < press f w y := fun _ hy => press_pos hf hw (outer_mem hf hy)
  exact (term_cont hn hf hw hc continuousOn_const hp
    (fun _ _ => right_mem_Icc.mpr (hf.level low_band).2.le)).sub
      (term_cont hn hf hw hc continuousOn_id hp (fun _ hy => Ico_subset_Icc_self hy))

theorem term_diff_abs (hy : y ∈ Ico (f.z sLow) 1) :
    |termDiff d f w y| ≤ CutCost.envelope d f w y * (52191/100000 * Sweep.reach f) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  have hj := Ico_subset_Icc_self hy
  have h (x : ℝ) (hx : x ∈ levels) : |extended f w (press f w y) x| ≤
      52191/100000 * Sweep.reach f := by
    have he := extended_bounds hf hw hp hx
    rw [abs_of_nonneg he.1]
    exact he.2
  have he := CutCost.cut_difference_abs (CutCost.end_mem hn hf hw hp).1
    (W_bounds hn hf hw hp hj).1 (ext_level hf hj) (extended_space hf hw hp) h
  exact he.trans (mul_le_mul_of_nonneg_right (CutCost.change_cost hn hf hw hp hj)
    (mul_nonneg (by norm_num) (reach_pos hf).le))

omit hw in
theorem flux_integrable {F : ℝ → ℝ} (hr : Regular f w)
    (hc : ContinuousOn F (Ico (f.z sLow) 1)) (hC : 0 ≤ C)
    (h : ∀ y ∈ Ico (f.z sLow) 1, |F y| ≤ C*(1-y)) :
    IntegrableOn (fun y => F y * deriv (press f w) y) (Ico (f.z sLow) 1) := by
  obtain ⟨L,_,hg⟩ := hr.grad_bound hn hf
  apply bounded_int (C := C * L) (hc.mul (hr.grad_out hn hf))
  intro y hy
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_mul_of_nonneg_right (h _ hy) (abs_nonneg _)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hg _ hy) hC))

theorem term_int (hr : Regular f w) :
    IntegrableOn (fun y => termDiff d f w y * deriv (press f w) y) (Ico (f.z sLow) 1) := by
  obtain ⟨C,hC,h⟩ := CutCost.width_decay hn hf hw
  have he := reach_pos hf
  refine flux_integrable (C := C*(52191/100000 * Sweep.reach f)) hn hf hr
    (term_diff_cont hn hf hw) (by positivity) (fun y hy => ?_)
  rw [mul_right_comm C]
  exact (term_diff_abs hn hf hw hy).trans
    (mul_le_mul_of_nonneg_right (h _ hy) (by positivity))

end ShiftMode

end PeriodicFronts
