module
public import Solutions.TrialCenterWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Order and the two signs of the endpoint primitive
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem opt_anti (hy : y ∈ Icc (0:ℝ) 1) :
    AntitoneOn (fun p => optValue d f w p y) (Ioi 0) := by
  intro p hp q hq he
  have hl := opt_mem hn hf hw hq hy.2
  apply le_trans _ (cut_maximal hn hf hw hp hy hl)
  change optValue d f w q y ≤ cutValue d f w p y (optWidth d f w q y)
  rw [optValue,cutValue,cutValue]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub _ le_rfl
  apply add_le_add _ le_rfl
  refine setIntegral_mono_on ((cut_trial_int hf hw hq hl.1).mono_set (inside_closed hy))
    ((cut_trial_int hf hw hp hl.1).mono_set (inside_closed hy)) measurableSet_Ico ?_
  intro x hx
  have hu := inside_closed hy hx
  exact mul_le_mul_of_nonneg_left ((velocity_anti hf hw (levels_open hu)).antitoneOn hp hq he)
    (cutWeight_mem hl.1 hu.2.le).1

theorem endpoint_neg (hp : center d f w ≤ p) : optValue d f w p 1 ≤ 0 :=
  (opt_anti hn hf hw (right_mem_Icc.mpr zero_le_one)
    (center_pos hn hf hw) ((center_pos hn hf hw).trans_le hp) hp).trans_eq (opt_center hn hf hw)

theorem endpoint_pos (hp : 0 < p) (hc : p ≤ center d f w) : 0 ≤ optValue d f w p 1 :=
  (opt_center hn hf hw).symm.trans_le
    (opt_anti hn hf hw (right_mem_Icc.mpr zero_le_one) hp (center_pos hn hf hw) hc)

theorem endpoint_min (hp : 0 < p) :
    (∫ q in p..center d f w, optValue d f w q 1) ≥ 0 := by
  rcases le_total p (center d f w) with he|he
  · exact intervalIntegral.integral_nonneg he (fun _ hq => endpoint_pos hn hf hw
      (hp.trans_le hq.1) hq.2)
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg he fun _ hq => neg_nonneg.mpr (endpoint_neg hn hf hw hq.1)

end TrialFlow

end PeriodicFronts
