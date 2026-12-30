module
public import Solutions.ShiftFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit simultaneous cap on the nonlinear residual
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

def remainderCap (f : Shape) :=
  min (34052/100000) (344/1000 * √(TraceCost.span f))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem ordinary_le : ordinary f w v ≤ 17877/100000 := by
  have hi := share_bounds hf hw hv
  rw [ordinary,envelope]
  rcases le_total (share f w v) (1-share f w v) with hl|hl
  · rw [max_eq_left hl]
    linarith only [hi.1]
  rw [max_eq_right hl]
  linarith only [hi.2]

theorem brief_le : brief f w v ≤ 344/1000 * (525/1000) := by
  have hi := share_bounds hf hw hv
  rw [brief,envelope]
  rcases le_total (share f w v) (1-share f w v) with hl|hl
  · rw [max_eq_left hl]
    linarith only [hl]
  rw [max_eq_right hl]
  linarith only [hi.2]

theorem error_cap : errorRate f w v ≤ remainderCap f := by
  have hi := weight_lower hf hw hv
  rw [errorRate,remainderCap,div_le_iff₀ (weight_pos hf hw hv),min_mul_of_nonneg _ _
    (weight_pos hf hw hv).le]
  apply min_le_min
  · linarith only [hi,ordinary_le hf hw hv]
  rw [mul_right_comm (344/1000:ℝ)]
  exact mul_le_mul_of_nonneg_right ((brief_le hf hw hv).trans
    (mul_le_mul_of_nonneg_left hi.le (by norm_num))) (sqrt_nonneg _)

include hn
omit hv in
theorem residual_rate (hr : Regular f w) (hp : 0 < p) (hx : x ∈ levels) :
    |residual f w p x| ≤
      errorRate f w (velocity f w x p) * (TrialFlow.trial d f w).Ni := by
  have hl := law_of_smooth (regularity hr) (hf.level low_band) (Ceiling.crossing_interior hn hf low_band).1 (field_end hf w)
  rw [interior hf hr,sqrt_sq (Ni_nonneg d f w)] at hl
  have hi := approximation hn hf hw (velocity_pos hf hw (levels_open hx) hp) hl
  rw [response_field hf hw hp hx,field_signal hf w high_band] at hi
  rw [residual_eq hf hw hx hp,high,dilation]
  rw [multiplier] at hi
  convert hi using 2
  ring

omit hv in
theorem residual_cap (hr : Regular f w) (hp : 0 < p) (hx : x ∈ levels) :
    |residual f w p x| ≤ remainderCap f * (TrialFlow.trial d f w).Ni :=
  (residual_rate hn hf hw hr hp hx).trans
    (mul_le_mul_of_nonneg_right (error_cap hf hw (velocity_pos hf hw (levels_open hx) hp))
      (Ni_nonneg d f w))

end ShiftMode

end PeriodicFronts
