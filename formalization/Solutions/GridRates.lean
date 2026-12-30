module
public import Solutions.GridRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Changing scale and comparing nonnegative grid quantities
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

def downRate (i n o : ℕ) := i*n/o
def upRate (i n o : ℕ) := downRate i n o + 1
def point (i : ℕ) := i * 10^43

theorem rate_repr (i n o : ℕ) :
    val i * ((n:ℝ)/o) = ((↑(i*n:ℕ):ℝ)/o)/base := by
  rw [val,Nat.cast_mul]
  ring

theorem low_rate (i n o : ℕ) : val (downRate i n o) ≤ val i * ((n:ℝ)/o) := by
  rw [rate_repr]
  exact div_le_div_of_nonneg_right Nat.cast_div_le base_real.le

theorem high_rate (i n o : ℕ) : val i * ((n:ℝ)/o) ≤ val (upRate i n o) := by
  rw [rate_repr]
  exact div_le_div_of_nonneg_right (round_up _ _) base_real.le

theorem factor (n i : ℕ) : val (n*i) = (n:ℝ)*val i := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

theorem single (i : ℕ) : val (point i) = (i:ℝ)/100000 := by
  norm_num [val,point,base]
  ring

theorem mul_low (ha : val i ≤ x) (hb : val j ≤ y) : val (downMul i j) ≤ x*y :=
  (lo_mul _ _).trans (mul_le_mul ha hb (nn _) ((nn _).trans ha))

theorem mul_high (hy : 0 ≤ y) (ha : x ≤ val i) (hb : y ≤ val j) : x*y ≤ val (upMul i j) :=
  (mul_le_mul ha hb hy (nn _)).trans (hi_mul _ _)

theorem div_low (hy : 0 < y) (ha : val i ≤ x) (hb : y ≤ val j) : val (downDiv i j) ≤ x/y :=
  (lo_div _ _).trans ((div_le_div_of_nonneg_left (nn _) hy hb).trans
    (div_le_div_of_nonneg_right ha hy.le))

theorem div_high (hj : 0 < val j) (ha : x ≤ val i) (hb : val j ≤ y) : x/y ≤ val (upDiv i j) :=
  ((div_le_div_of_nonneg_right ha (hj.le.trans hb)).trans
    (div_le_div_of_nonneg_left (nn _) hj hb)).trans (hi_div _ _)

theorem mul_sub_low (h : y ≤ 1) (hi : val i ≤ x) (hj : y ≤ val j) :
    val (downMul i (base-j)) ≤ x*(1-y) := by
  refine mul_low hi ?_
  rw [sub_eq,one]
  exact max_le (sub_le_sub_left hj _) (sub_nonneg.mpr h)

end Grid

end PeriodicFronts
