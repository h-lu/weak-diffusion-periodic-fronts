module
public import Solutions.GeometricLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalization of the trial deficit by the attained pressure floor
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

theorem volume_bound (hy : y ∈ levels) : (1+y)*FixedTail.volumeFactor y ≤ 2*(1-y) := by
  have hh := add_pos_of_pos_of_nonneg one_pos hy.1
  have he := mul_le_mul_of_nonneg_left (FixedTail.volume_bound hy) hh.le
  rw [mul_add,← mul_assoc (1+y) (1/(1+y)),mul_one_div_cancel hh.ne'] at he
  linarith only [he,sq_nonneg (1-y)]

theorem unit_aux (he : 0 < C) (hp : 1/C < p)
    (hz : 0 ≤ z) (hu : (1+z)*a ≤ 2*(1-z)) (hl : l ≤ (p*C-1)*a) :
    (1+z)*(1/C)*l ≤ 2*(1-z)*(p-1/C) := by
  have hc := (div_lt_iff₀ he).mp hp
  apply le_of_mul_le_mul_left _ he
  have h₁ := mul_le_mul_of_nonneg_left hl (add_nonneg zero_le_one hz)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_pos.mpr hc).le
  have h₃ : C*(1/C) = 1 := mul_one_div_cancel he.ne'
  linarith only [h₁,h₂,congrArg (· *((1+z)*l + 2*(1-z))) h₃]

theorem loss_unit (h : Recur.Peak d w G) :
    let f := G 0
    let p := TrialFlow.project d f w
    let e := 1/Ceiling.scaled d
    (1+f.z sLow)*e*lossAt d f w ≤ 2*(1-f.z sLow)*(p-e) := by
  have hf := h.occurs.1 0
  have hy := hf.level low_band
  have hp := project_pos (d := d) hf h.speed
  have he := FixedTail.excess_le h.near h.speed h.occurs 0 hy hp
  rw [actual_outside hf] at he
  refine unit_aux (Ceiling.scaled_pos h.near.low) (PowerHardy.floor_project h)
    hy.1 (volume_bound hy) ?_
  have hh : 0 ≤ Sweep.reach (G 0)-tariff (G 0) := by
    unfold tariff
    linarith only [Sweep.reach_pos hf]
  unfold lossAt UpperPrice.loss
  linarith only [he,mul_nonneg (mul_nonneg hp.le hh) (sq_nonneg (1-(G 0).z sLow))]

end GeometricLoss

end PeriodicFronts
