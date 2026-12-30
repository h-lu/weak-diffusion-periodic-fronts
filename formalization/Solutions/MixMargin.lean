module
public import Solutions.MixWeightDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# How the endpoint dissipation pays for the centered term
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

def reserve (ε x : ℝ) := R.δ*((1-R.β)*α*k)*R.W ε x

theorem reserve_nonneg (he : 0 ≤ ε) (hx : x ∈ openLevels) : 0 ≤ R.reserve ε x :=
  (mul_pos (mul_pos R.small R.rate_pos) (R.W_pos he hx)).le

theorem reserve_rate (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    2*R.γ*R.P ε x ≤ R.reserve ε x := by
  refine (mul_le_mul_of_nonneg_left (R.P_upper he hx)
    (mul_pos (by norm_num) R.decay).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right R.slow (R.W_pos he hx).le

theorem reserve_edge (he : 0 ≤ ε) (hx : x ∈ openLevels) (ha : k ≤ a₀) :
    2*K*R.δ*(1+ε) ≤ 4*(a₀*B x)*(1+ε) + R.reserve ε x := by
  have hh := mul_le_mul_of_nonneg_right (R.edge x hx) (by positivity : 0 ≤ 1+ε)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (B_pos hx).le)
    (by positivity : 0 ≤ 1+ε)
  have hl := mul_le_mul_of_nonneg_left (R.W_lower he hx) (mul_pos R.small R.rate_pos).le
  unfold reserve
  linarith only [hh,hu,hl]

theorem operator_W_le (he : 0 ≤ ε) (hx : x ∈ openLevels) :
    operator (R.W ε) x ≤ -(2*(1-R.β)*α)*R.W ε x := by
  unfold W
  rw [operator_sum (power_smooth α) (power_smooth R.β) hx]
  have ha := operator_power_le R.low R.high (left_mem_Icc.mpr R.gap.le) hx
  have hb := operator_power_le R.low R.high (right_mem_Icc.mpr R.gap.le) hx
  linarith only [ha,mul_le_mul_of_nonneg_left hb he]

theorem operator_P_le (he : 0 ≤ ε) (hx : x ∈ openLevels) (ha : k ≤ a₀) :
    a₀*operator (R.P ε) x + 2*R.γ*R.P ε x ≤ -2*(a₀*B x)*(1+ε) - R.reserve ε x := by
  have hh := mul_le_mul_of_nonneg_left (R.operator_W_le he hx)
    (mul_pos (R.elliptic.trans_le ha) R.small).le
  have hu := mul_le_mul_of_nonneg_right ha
    (mul_pos (mul_pos R.small (mul_pos (sub_pos.mpr R.high) R.low)) (R.W_pos he hx)).le
  have hv : operator (R.P ε) x = -2*B x*(1+ε) + R.δ*operator (R.W ε) x := by
    unfold P
    rw [operator_sum (f := fun _ => 1+ε) contDiffOn_const (R.W_smooth ε) hx,
      operator,dxx_const _ hx,dx_const]
    ring
  rw [hv]
  have hr := R.reserve_rate he hx
  unfold reserve at hr ⊢
  linarith only [hh,hu,hr]

end Envelope

end Mix

end PeriodicFronts
