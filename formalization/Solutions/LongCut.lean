module
public import Solutions.LongBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A spatial cut with logarithmic cost
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def edgePoint (T : ℝ) := 1-1/(2*T^3)

theorem edge_mem (h : 8/3 ≤ T) : edgePoint T ∈ levels := by
  have hp := lower h
  have hi : 1/(2*T^3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) h 3]
  exact ⟨sub_nonneg.mpr hi,sub_lt_self _ (by positivity)⟩

theorem edge_distance (h : 8/3 ≤ T) : distance (edgePoint T) ≤ 7/10 + 9*T/16 := by
  have hp := lower h
  have hz := edge_mem h
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hz.1)
    (show 1+edgePoint T ≤ 2 by linarith only [hz.2])
  rw [Reset.distance_log hz,show 1-edgePoint T = 1/(2*T^3) by unfold edgePoint; ring,
    log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) (by positivity),
    log_pow,Nat.cast_ofNat]
  linarith only [hl,log_upper h,Real.log_two_lt_d9]

theorem edge_below (h : 8/3 ≤ T) (hz : z ∈ levels) (hx : distance z = T^4) :
    edgePoint T ∈ Icc 0 z := by
  refine ⟨(edge_mem h).1,(Reset.distance_inc.le_iff_le (edge_mem h) hz).mp ?_⟩
  rw [hx]
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 3) (lower h).le
  linarith only [hi,h,edge_distance h]

theorem numeric (h : 8/3 ≤ T) :
    ((7/10+9*T/16)*ratio T + 1/(2*T^3)*(4/5))*height T ≤ 481/1000 := by
  have hp := lower h
  rw [ratio,height]
  field_simp
  linarith only [h]

theorem cut_bound (h : 8/3 ≤ T) (hz : z ∈ levels) :
    (distance (edgePoint T)*ratio T + (z-edgePoint T)*(4/5))*height T ≤ 481/1000 := by
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (edge_distance h) (ratio_pos h).le)
    (mul_le_mul_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 4/5))) (height_pos h).le) (numeric h)
  rw [edgePoint]
  linarith only [hz.2]

end LongRange

end PeriodicFronts
