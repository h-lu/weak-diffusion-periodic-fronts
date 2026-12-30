module
public import Solutions.LongResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Explicit constants for the spatial pressure majorants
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

theorem lower (h : 8/3 ≤ T) : 0 < T := lt_of_lt_of_le (by norm_num) h

theorem threshold_pos (h : 8/3 ≤ T) : 0 < threshold T :=
  mul_pos (by norm_num) (lower h)

theorem scale_pos (h : 8/3 ≤ T) : 0 < scale T :=
  mul_pos (by norm_num) (pow_pos (lower h) _)

theorem ratio_pos (h : 8/3 ≤ T) : 0 < ratio T :=
  div_pos (by norm_num) (pow_pos (lower h) _)

theorem ratio_le (h : 8/3 ≤ T) : ratio T ≤ 51/1000 := by
  rw [ratio,div_le_iff₀ (pow_pos (lower h) _)]
  linarith only [pow_le_pow_left₀ (by norm_num) h 3]

theorem price_le (h : 8/3 ≤ T) :
    price T * (40/11/blend (threshold T)) ≤ 29/25*T := by
  have hp := blend_pos (threshold_pos h).le
  have ht := lower h
  rw [← mul_div_assoc,div_le_iff₀ hp,price,blend,threshold]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1)
  linarith only [mul_nonneg ht.le (sq_nonneg (T-7/2)),sq_nonneg T,ht]

theorem budget_le (h : 8/3 ≤ T) : budget (4/5) (price T) (threshold T) ≤ scale T*ratio T := by
  have ht := lower h
  have he : scale T*ratio T = 57/25*T := by
    unfold scale ratio
    field_simp
    <;> ring
  rw [budget,he]
  have hu := price_le h
  unfold threshold at *
  linarith only [hu]

theorem log_lower : log (8/3) ≤ 1 :=
  (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])

theorem log_upper (h : 8/3 ≤ T) : log T ≤ 3*T/8 := by
  have hp := lower h
  have ha := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 8/3))
  rw [log_div hp.ne' (by norm_num)] at ha
  linarith only [log_lower,ha]

end LongRange

end PeriodicFronts
