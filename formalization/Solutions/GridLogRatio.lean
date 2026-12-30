module
public import Solutions.GridLogMantissa
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Directed bounds on logarithms of arbitrary ordered grid points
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

def logRatio (i j : ℕ) : Band :=
  literal (exponent i j) * logTwo + shortLog i (shifted i j)

theorem log_shift (hj : 0 < j) (he : j ≤ i) :
    log (val i/val j) = (exponent i j:ℝ)*log 2 + log (val i/val (shifted i j)) := by
  have ha := pos hj
  have hb := pos (hj.trans_le he)
  have hc : 0 < (2:ℝ)^exponent i j := by positivity
  rw [shift_val,Real.log_div hb.ne' ha.ne',Real.log_div hb.ne' (mul_pos hc ha).ne',
    Real.log_mul hc.ne' ha.ne',Real.log_pow]
  ring

theorem ratio_log (hj : 0 < j) (he : j ≤ i) :
    Hit (logRatio i j) (log (val i/val j)) := by
  rw [log_shift hj he]
  exact ((number _).mul log_two_hit).add
    (short_log (shift_pos i hj) (shift_le hj he) (twice_shift i hj).le)

theorem ratio_difference (hj : 0 < j) (he : j ≤ i) :
    Hit (logRatio i j) (log (val i)-log (val j)) := by
  rw [← Real.log_div (pos (hj.trans_le he)).ne' (pos hj).ne']
  exact ratio_log hj he

def logSum (i : ℕ) := logRatio (base+i) base

theorem log_sum (i : ℕ) : Hit (logSum i) (log (1+val i)) := by
  have h := ratio_difference base_pos (Nat.le_add_right base i)
  rw [add,one,Real.log_one,sub_zero] at h
  exact h

end Grid

end PeriodicFronts
