module
public import Solutions.GeometricGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A lower bound for the trial mass deficit above the center pressure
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (hp : center d f w < TrialFlow.project d f w)

include hp

theorem loss_add (ht : t ≤ 1 + (1/4-center d f w*tariff f)*
    ((1-pivot d f w)+(1-f.z sLow))) :
    gap d*(TrialFlow.project d f w-center d f w) +
      t*((1-pivot d f w)-(1-f.z sLow)) ≤ lossAt d f w := by
  have he := shell_both hf hw (center_pos hn hf hw) hp.le (pivot_mem hn hf hw)
    (hf.level low_band) (order_above hn hf hw hp).1 ht
  rw [pivot_mass hn hf hw] at he
  unfold lossAt UpperPrice.loss
  linarith only [he]

theorem square (ha : 0 ≤ a) (ha' : a ≤ (1+pivot d f w)*scaledMass d)
    (ht : 0 ≤ t) (ht' : t ≤ 1 + (1/4-center d f w*tariff f)*
      ((1-pivot d f w)+(1-f.z sLow)))
    (hb : t ≤ 2*b) (hb' : 1-pivot d f w ≤ 2*(1+pivot d f w)*(b-1)) :
    (t*a)^2*jump d f w^2*(1-f.z sLow)*(TrialFlow.project d f w*gap d) ≤
      b*lossAt d f w^2 := by
  rw [jump,abs_of_pos (sub_pos.mpr hp)]
  refine cost_square (sub_pos.mpr (hf.level low_band).2).le
    (sub_pos.mpr (pivot_mem hn hf hw).2) (sub_le_sub_left (order_above hn hf hw hp).1 _)
    (project_pos hf hw) hn.1.le (sub_pos.mpr hp).le ht hb ?_
    (jump_cost hn hf hw hp ha') ha (loss_add hn hf hw hp ht')
  linarith only [center_cost hn hf hw hb']

theorem loss_pos : 0 < lossAt d f w := by
  have hr := mul_pos hn.1 (sub_pos.mpr hp)
  have he := JointMass.above hn hf hw hp
  have hs := radius_pos hn hf hw
  have hf' := scaled_pos hn
  rw [JointMass.cost,abs_of_pos (sub_pos.mpr hp)] at he
  unfold lossAt UpperPrice.loss
  linarith only [hr,he,mul_pos (mul_pos hs hf') (sub_pos.mpr hp),
    mul_nonneg hs.le (mismatch_nonneg hn hf hw)]

end GeometricLoss

end PeriodicFronts
