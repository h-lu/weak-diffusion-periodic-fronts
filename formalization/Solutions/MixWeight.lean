module
public import Solutions.MixEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The regularized comparison function
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Envelope
variable (R : Envelope α k K)

def W (ε x : ℝ) := power α x + ε*power R.β x

def P (ε x : ℝ) := 1+ε + R.δ * R.W ε x

theorem W_smooth (ε : ℝ) : Smooth (R.W ε) :=
  (power_smooth α).add (contDiffOn_const.mul (power_smooth R.β))

theorem P_smooth (ε : ℝ) : Smooth (R.P ε) :=
  contDiffOn_const.add (contDiffOn_const.mul (R.W_smooth ε))

theorem P_even (ε x : ℝ) : R.P ε |x| = R.P ε x := by simp only [P,W,power_even]

theorem P_origin (ε : ℝ) : R.P ε 0 = (1+ε)*(1+R.δ) := by
  simp only [P,W,power_zero]
  ring

theorem W_lower (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    (1+ε)*power α x ≤ R.W ε x := by
  rw [W,add_mul,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (power_mono hx R.gap.le) he) _

theorem W_one (he : 0 ≤ ε) (hx : x ∈ openLevels) : 1+ε ≤ R.W ε x :=
  (le_mul_of_one_le_right (by positivity) (power_one R.low.le hx)).trans (R.W_lower he hx)

theorem W_pos (he : 0 ≤ ε) (hx : x ∈ openLevels) : 0 < R.W ε x :=
  (show 0 < 1+ε by positivity).trans_le (R.W_one he hx)

theorem P_pos (he : 0 ≤ ε) (hx : x ∈ openLevels) : 0 < R.P ε x :=
  add_pos (by positivity) (mul_pos R.small (R.W_pos he hx))

theorem P_min (he : 0 ≤ ε) (hx : x ∈ openLevels) : R.P ε 0 ≤ R.P ε x := by
  rw [P_origin,P]
  linarith only [mul_le_mul_of_nonneg_left (R.W_one he hx) R.small.le]

theorem P_upper (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    R.P ε x ≤ (1+R.δ)*R.W ε x := by
  rw [P,add_mul,one_mul]
  exact add_le_add_left (R.W_one he hx) _

theorem P_lower (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    R.δ*power α x ≤ R.P ε x := by
  have hu : power α x ≤ R.W ε x :=
    le_add_of_nonneg_right (mul_nonneg he (power_pos R.β hx).le)
  exact (mul_le_mul_of_nonneg_left hu R.small.le).trans (le_add_of_nonneg_left (by positivity))

theorem P_tail (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    R.δ*ε*power R.β x ≤ R.P ε x := by
  rw [mul_assoc]
  have hu : ε*power R.β x ≤ R.W ε x := le_add_of_nonneg_left (power_pos α hx).le
  exact (mul_le_mul_of_nonneg_left hu R.small.le).trans (le_add_of_nonneg_left (by positivity))

theorem P_limit (x : ℝ) : Tendsto (fun ε => R.P ε x) (𝓝[>] 0) (𝓝 (1+R.δ*power α x)) := by
  have hh : Continuous (fun ε => R.P ε x) := by unfold P W; fun_prop
  simpa [P,W] using hh.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

end Envelope

end Mix

end PeriodicFronts
