module
public import Solutions.CenterRebase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation of the projection point and the interface contribution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CenterLaw
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def full (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  (TrialFlow.trial d f w).primitive p 1

def join (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  ∫ p in center d f w..base f w, full d f w p

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem full_cont : ContinuousOn (full d f w) (Ioi 0) :=
  primitive_p hf hw hn (right_mem_Icc.mpr (hf.level low_band).2.le)

theorem full_int (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (full d f w) volume a b :=
  ((full_cont hn hf hw).mono (pos_interval ha hb)).intervalIntegrable

theorem join_mean :
    ∃ p ∈ uIcc (center d f w) (base f w), 0 < p ∧
      join d f w = (base f w - center d f w)*full d f w p := by
  have hc := center_pos hn hf hw
  have hb := base_pos hf hw
  obtain ⟨p,hp,he⟩ := TraceCost.pressure_mean (full_cont hn hf hw) hc hb
  exact ⟨p,hp,pos_interval hc hb hp,he⟩

theorem second_sub :
    (TrialFlow.trial d f w).second =
      (∫ p in project d f w..base f w, full d f w p) -
      (∫ p in project d f w..base f w, (TrialFlow.trial d f w).primitive p (f.z sLow)) := by
  have hp : 0 < project d f w := project_pos hf hw
  have hb := base_pos hf hw
  have hi := ((primitive_p hf hw hn (left_mem_Icc.mpr (hf.level low_band).2.le)).mono
    (pos_interval hp hb)).intervalIntegrable (μ := volume)
  exact intervalIntegral.integral_sub (full_int hn hf hw hp hb) hi

theorem interior_sum :
    (TrialFlow.trial d f w).first + (TrialFlow.trial d f w).second + (TrialFlow.trial d f w).third =
      (∫ x in Ico 0 (f.z sLow), direct d f w x) + join d f w := by
  have hp : 0 < project d f w := project_pos hf hw
  have he : (TrialFlow.trial d f w).third +
      (∫ p in project d f w..base f w, full d f w p) = join d f w :=
    intervalIntegral.integral_add_adjacent_intervals
      (full_int hn hf hw (center_pos hn hf hw) hp) (full_int hn hf hw hp (base_pos hf hw))
  rw [first_split hf hw hn,second_sub hn hf hw,← he]
  ring

end CenterLaw

end PeriodicFronts
