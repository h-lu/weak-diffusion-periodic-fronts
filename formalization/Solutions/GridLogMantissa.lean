module
public import Solutions.GridLogShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A positive argument reduced to an odd series on the first third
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

def logArg (i j : ℕ) := (val i-val j)/(val i+val j)
def logInput (i j : ℕ) : Band := (atGrid i-atGrid j)/(atGrid i+atGrid j)

theorem log_arg (hj : 0 < j) (he : j ≤ i) : Hit (logInput i j) (logArg i j) :=
  ((grid _).sub (grid _) (mono he)).div ((grid i).add (grid j))
    (show 0 < i+j from by omega)

theorem log_arg_le (hj : 0 < j) (hu : i ≤ 2*j) : logArg i j ≤ 1/3 := by
  have ha := pos hj
  have hb := mono hu
  rw [factor,Nat.cast_ofNat] at hb
  exact (div_le_iff₀ (add_pos_of_nonneg_of_pos (nn _) ha)).mpr (by linarith only [hb])

theorem log_arg_ratio (hj : 0 < j) :
    (1+logArg i j)/(1-logArg i j) = val i/val j := by
  have hb := pos hj
  have hi : 0 < val i + val j := add_pos_of_nonneg_of_pos (nn _) hb
  have h₁ : 0 < 1-logArg i j := sub_pos.mpr ((div_lt_one hi).mpr (by linarith only [hb]))
  apply (div_eq_div_iff h₁.ne' hb.ne').mpr
  unfold logArg
  field_simp
  ring

def shortLog (i j : ℕ) := 2 * logPart (logInput i j) 8

theorem short_log (hj : 0 < j) (he : j ≤ i) (hu : i ≤ 2*j) :
    Hit (shortLog i j) (log (val i/val j)) := by
  have h := (numeral 2).mul ((log_arg hj he).logPart (log_arg_le hj hu) 8)
  rw [log_arg_ratio hj,← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul] at h
  exact h

end Grid

end PeriodicFronts
