module
public import Solutions.ShiftLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed rank estimate and an interior error bound with no intermediate pressure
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem residual_rank (hp : 0 < p) (hx : x ∈ levels) (S : Test) :
    let v := velocity f w x p
    let z := f.z sLow
    let N := (TrialFlow.trial d f w).Ni
    |2*read z (TraceCost.field f w) S*residual f w p x -
      N^2 * (pairing f w v S - multiplier f w v * gram z S (probe z (f.z sHigh)))| ≤
      N^2 * (errorRate f w v * √(gram z S S)) := by
  have hu := regularity hr
  have hz := hf.level low_band
  have he := field_end hf w
  have hv := velocity_pos hf hw (levels_open hx) hp
  have hi := approximation hn hf hw hv (law_of_reflection hu hz
    (Ceiling.crossing_interior hn hf low_band).1 he S)
  rw [response_reflect hn hf hw hv hu he,reflect_eq hu hz he S (crossing_mem hf high_band),
    response_field hf hw hp hx,interior hf hr,field_signal hf w high_band,multiplier] at hi
  dsimp only
  rw [residual_eq hf hw hx hp,dilation,high,multiplier]
  convert hi using 1
  · congr 1
    ring
  · ring

theorem direct_error (hx : x ∈ levels) :
    |CenterLaw.direct d f w x -
      dev f w x * high f w * takeUp f w x (CenterLaw.base f w) (press f w x)| ≤
      |dev f w x| * (remainderCap f * (TrialFlow.trial d f w).Ni) := by
  obtain ⟨q,_,hq,he⟩ := slice_secant hf hw hx (CenterLaw.base_pos hf hw) (press_pos hf hw hx)
  rw [CenterLaw.direct,he,show press f w x - CenterLaw.base f w = dev f w x from rfl,
    mul_add,← mul_assoc,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_left (residual_cap hn hf hw hr hq hx) (abs_nonneg _)

end ShiftMode

end PeriodicFronts
