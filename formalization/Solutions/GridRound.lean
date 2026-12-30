module
public import Solutions.GridBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Directed products and quotients on the grid
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ}

def downMul (i j : ℕ) := i*j/base
def upMul (i j : ℕ) := downMul i j + 1
def downDiv (i j : ℕ) := i*base/j
def upDiv (i j : ℕ) := downDiv i j + 1

theorem round_up (i j : ℕ) : (i:ℝ)/j ≤ (↑(i/j+1:ℕ):ℝ) := by
  rcases j.eq_zero_or_pos with he|he
  · rw [he,Nat.cast_zero,div_zero]
    exact Nat.cast_nonneg _
  rw [div_le_iff₀ (Nat.cast_pos.mpr he),mul_comm,← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.lt_mul_div_succ i he).le

theorem mul_repr (i j : ℕ) :
    val i*val j = ((↑(i*j:ℕ):ℝ)/base)/base := by
  rw [val,val,Nat.cast_mul]
  ring

theorem div_repr (i j : ℕ) :
    val i/val j = ((↑(i*base:ℕ):ℝ)/j)/base := by
  have hb := base_real
  rw [val,val,Nat.cast_mul,div_div_div_comm,div_self hb.ne',div_one,div_right_comm,mul_div_cancel_right₀ _ hb.ne']

theorem lo_mul (i j : ℕ) : val (downMul i j) ≤ val i*val j := by
  rw [mul_repr]
  exact div_le_div_of_nonneg_right Nat.cast_div_le base_real.le

theorem hi_mul (i j : ℕ) : val i*val j ≤ val (upMul i j) := by
  rw [mul_repr]
  exact div_le_div_of_nonneg_right (round_up _ _) base_real.le

theorem lo_div (i j : ℕ) : val (downDiv i j) ≤ val i/val j := by
  rw [div_repr]
  exact div_le_div_of_nonneg_right Nat.cast_div_le base_real.le

theorem hi_div (i j : ℕ) : val i/val j ≤ val (upDiv i j) := by
  rw [div_repr]
  exact div_le_div_of_nonneg_right (round_up _ _) base_real.le

end Grid

end PeriodicFronts
