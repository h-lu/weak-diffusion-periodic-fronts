module
public import Solutions.ObservedRebase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two pressure secants for the interface and the center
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem at_pressure (ha : 0 < a) :
    let b := TrialFlow.trial d f w
    b.first + b.second + b.third = bulk d f w a +
      (∫ p in a..CenterLaw.base f w, jump d f w p) +
      ∫ p in center d f w..a, full d f w p := by
  have hb := base_pos hf hw
  have hc := center_pos hn hf hw
  have hi := ((primitive_p hf hw hn (left_mem_Icc.mpr (hf.level low_band).2.le)).mono
    (pos_interval ha hb)).intervalIntegrable (μ := volume)
  have hj : (∫ p in a..CenterLaw.base f w, jump d f w p) =
      (∫ p in a..CenterLaw.base f w, full d f w p) -
      (∫ p in a..CenterLaw.base f w, (TrialFlow.trial d f w).primitive p (f.z sLow)) :=
    intervalIntegral.integral_sub (full_int hn hf hw ha hb) hi
  have he := intervalIntegral.integral_add_adjacent_intervals (full_int hn hf hw hc ha)
    (full_int hn hf hw ha hb)
  dsimp only
  rw [interior_sum hn hf hw,CenterLaw.join,← he,bulk_sub hn hf hw ha hb,hj]
  change bulk d f w (CenterLaw.base f w) + _ = _
  ring

theorem secants (ha : 0 < a) :
    ∃ p ∈ uIcc a (CenterLaw.base f w), 0 < p ∧
    ∃ q ∈ uIcc (center d f w) a, 0 < q ∧
      let b := TrialFlow.trial d f w
      b.first + b.second + b.third = bulk d f w a +
        (CenterLaw.base f w - a)*jump d f w p + (a-center d f w)*full d f w q := by
  have hb := base_pos hf hw
  have hc := center_pos hn hf hw
  obtain ⟨p,hp,he⟩ := pressure_mean (jump_cont hn hf hw) ha hb
  obtain ⟨q,hq,hh⟩ := pressure_mean (full_cont hn hf hw) hc ha
  refine ⟨p,hp,pos_interval ha hb hp,q,hq,pos_interval hc ha hq,?_⟩
  dsimp only
  rw [at_pressure hn hf hw ha,he,hh]

def reference (f : Shape) (w : ℝ → ℝ) := press f w (f.z sHigh)

omit hn in
theorem reference_pos : 0 < reference f w := press_pos hf hw (hf.level high_band)

omit hn hf hw in
theorem high_eq (f : Shape) (w : ℝ → ℝ) :
    ShiftMode.high f w = reference f w - CenterLaw.base f w := rfl

end ObservedMean

end PeriodicFronts
