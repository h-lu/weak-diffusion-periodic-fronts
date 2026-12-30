module
public import Solutions.ShiftDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the scaling response by an exact pressure primitive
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem dilation_deriv (hx : x ∈ levels) (hp : 0 < p) :
    HasDerivAt (fun r => -(r*velocity f w x r)) (dilation f w p x) p := by
  refine (((hasDerivAt_id' p).fun_mul (velocity_rate hf hw (levels_open hx) hp)).neg).congr_deriv ?_
  rw [dilation_eq hf hw hx hp]
  ring

theorem norm_cont (hx : x ∈ levels) :
    ContinuousOn (fun p => normSq f w p x) (Ioi (0:ℝ)) := by
  have ho := levels_open hx
  have hc := (constant_curve hf hw).square_cont
    (S := Ioi (0:ℝ)) (L := fun _ => 0) (Y := fun _ => B x) (P := id)
    continuousOn_const continuousOn_const continuousOn_id
    (fun _ _ => B_mem ho) (fun _ h => h)
  simp_rw [norm_eq hf hw ho]
  exact (continuousOn_const.mul hc).mul continuousOn_const

theorem dilation_cont (hx : x ∈ levels) :
    ContinuousOn (fun p => dilation f w p x) (Ioi (0:ℝ)) := by
  have ho := levels_open hx
  have hc : ContinuousOn (velocity f w x) (Ioi 0) :=
    fun _ hp => (velocity_rate hf hw ho hp).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun p => p*(B x*(f.travel w/width))/normSq f w p x) (Ioi 0) :=
    (continuousOn_id.mul continuousOn_const).div (norm_cont hf hw hx)
      (fun _ hp => (norm_pos hf hw ho hp).ne')
  exact (hi.sub hc).congr (fun _ hp => dilation_eq hf hw hx hp)

theorem dilation_int (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun p => dilation f w p x) volume a b :=
  ((dilation_cont hf hw hx).mono (pos_interval ha hb)).intervalIntegrable

theorem dilation_integral (hx : x ∈ levels) (ha : 0 < a) (hb : 0 < b) :
    (∫ p in a..b, dilation f w p x) = a*velocity f w x a - b*velocity f w x b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hp => dilation_deriv hf hw hx (pos_interval ha hb hp)) (dilation_int hf hw hx ha hb)]
  ring

end ShiftMode

end PeriodicFronts
