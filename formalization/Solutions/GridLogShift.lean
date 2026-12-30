module
public import Solutions.GridLogSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Log
/-!
# Dyadic scaling of a positive integer ratio
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def exponent (i j : ℕ) : ℕ := (i/j).log2
def shifted (i j : ℕ) := 2 ^ exponent i j * j

def logTwo : Band := ⟨6931471803*10^38,6931471808*10^38⟩

theorem log_two_hit : Hit logTwo (log 2) := by
  constructor
  · refine le_trans ?_ Real.log_two_gt_d9.le
    norm_num [logTwo,val,base]
  refine Real.log_two_lt_d9.le.trans ?_
  norm_num [logTwo,val,base]

theorem shift_pos (i : ℕ) (hj : 0 < j) : 0 < shifted i j :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hj

theorem shift_le (hj : 0 < j) (he : j ≤ i) : shifted i j ≤ i := by
  have hm := Nat.div_pos he hj
  rw [shifted,exponent,Nat.log2_eq_log_two]
  exact (Nat.le_div_iff_mul_le hj).mp (Nat.pow_log_le_self _ hm.ne')

theorem twice_shift (i : ℕ) (hj : 0 < j) : i < 2 * shifted i j := by
  have ht := Nat.lt_pow_succ_log_self (b := 2) (by decide) (i/j)
  rw [shifted,exponent,Nat.log2_eq_log_two,← mul_assoc,← pow_succ']
  exact (Nat.div_lt_iff_lt_mul hj).mp ht

theorem shift_val (i j : ℕ) :
    val (shifted i j) = (2:ℝ) ^ exponent i j * val j := by
  rw [shifted,factor,Nat.cast_pow,Nat.cast_ofNat]

end Grid

end PeriodicFronts
