module
public import Solutions.ObservedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Moving the pressure reference to an arbitrary positive value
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

def row (d : ℝ) (f : Shape) (w : ℝ → ℝ) (a x : ℝ) :=
  slice d f w a (press f w x) x

def jump (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  CutCost.change d f w p (f.z sLow)

def bulk (d : ℝ) (f : Shape) (w : ℝ → ℝ) (a : ℝ) :=
  ∫ x in Ico 0 (f.z sLow), row d f w a x

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem row_int (ha : 0 < a) : IntegrableOn (row d f w a) (Ico 0 (f.z sLow)) :=
  variable_int hf hw ha (press_cont hf hw) (fun _ hx => press_pos hf hw hx)

theorem row_point (ha : 0 < a) (hx : x ∈ levels) :
    ∃ p ∈ uIcc a (press f w x), 0 < p ∧
      row d f w a x = (press f w x-a) * (TrialFlow.trial d f w).response p x := by
  have hc : ContinuousOn (fun p => (TrialFlow.trial d f w).response p x) (Ioi 0) :=
    response_actual hf hw continuousOn_id continuousOn_const (fun _ ht => ht) (fun _ _ => hx)
  have hb := press_pos hf hw hx
  obtain ⟨p,hp,he⟩ := TraceCost.pressure_mean hc ha hb
  exact ⟨p,hp,pos_interval ha hb hp,he⟩

include hn

theorem jump_cont : ContinuousOn (jump d f w) (Ioi 0) :=
  (full_cont hn hf hw).sub (primitive_p hf hw hn (left_mem_Icc.mpr (hf.level low_band).2.le))

theorem bulk_sub (ha : 0 < a) (hb : 0 < b) :
    bulk d f w a = bulk d f w b +
      (∫ p in a..b, (TrialFlow.trial d f w).primitive p (f.z sLow)) := by
  have hi := variable_int (P := fun _ => b) hf hw ha continuousOn_const (fun _ _ => hb)
  rw [bulk,bulk,← slice_swap hn hf hw ha hb,add_comm,← integral_add hi (row_int hf hw hb)]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hy := short (hf.level low_band) hx
  exact (intervalIntegral.integral_add_adjacent_intervals (TrialFlow.response_int hf hw hy ha hb)
    (TrialFlow.response_int hf hw hy hb (press_pos hf hw hy))).symm

end ObservedMean

end PeriodicFronts
