module
public import Solutions.GeometricSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Gap and pressure bounds at the balanced crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open LongRange

theorem short_mass (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels) (hp : 0 < p)
    (hb : 1-y ≤ 2*(1+y)*(b-1)) :
    p*mass f w p (1-y) ≤ b*(1-y) := by
  refine ((FixedTail.mass_le hf hw hp hy).trans (FixedTail.volume_bound hy)).trans ?_
  have hu := add_pos_of_pos_of_nonneg one_pos hy.1
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,← mul_assoc (1+y) (1/(1+y)),mul_one_div_cancel hu.ne']
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hy.2.le)]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (hp : center d f w < TrialFlow.project d f w)


theorem center_cost (hb : 1-pivot d f w ≤ 2*(1+pivot d f w)*(b-1)) :
    center d f w*gap d ≤ b*(1-pivot d f w) := by
  have he := short_mass hf hw (pivot_mem hn hf hw) (center_pos hn hf hw) hb
  rwa [pivot_mass hn hf hw] at he

include hp

theorem jump_cost (ha : a ≤ (1+pivot d f w)*scaledMass d) :
    a*(TrialFlow.project d f w-center d f w) * √((1-f.z sLow)*(1-pivot d f w)) ≤
      (1-pivot d f w)-(1-f.z sLow) := by
  have he := (order_above hn hf hw hp).1
  have hi := MassDistance.split hn hf hw
  dsimp only at hi
  rw [abs_of_pos (sub_pos.mpr hp),abs_of_nonneg (sub_nonneg.mpr
    (Reset.distance_inc.monotoneOn (pivot_mem hn hf hw) (hf.level low_band) he))] at hi
  have hu := add_nonneg (mismatch_nonneg hn hf hw)
    (abs_nonneg (MassDistance.defect f w (TrialFlow.project d f w) (f.z sLow) -
      MassDistance.defect f w (center d f w) (pivot d f w)))
  have hz := add_pos_of_pos_of_nonneg one_pos (pivot_mem hn hf hw).1
  have hc : a*(TrialFlow.project d f w-center d f w) ≤
      (1+pivot d f w)*(distance (f.z sLow)-distance (pivot d f w)) := by
    linarith only [mul_le_mul_of_nonneg_right ha (sub_pos.mpr hp).le,
      congrArg ((1+pivot d f w)*·) hi,mul_nonneg hz.le hu]
  linarith only [distance_pair (pivot_mem hn hf hw) (hf.level low_band) he,
    mul_le_mul_of_nonneg_right hc (sqrt_nonneg ((1-f.z sLow)*(1-pivot d f w)))]

end GeometricLoss

end PeriodicFronts
