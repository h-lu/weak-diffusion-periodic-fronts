module
public import Solutions.LongLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic control of an upward displacement by the quotient of tail lengths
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

theorem log_32 : log 32 ≤ 7/2 := by
  rw [show (32:ℝ) = 2^5 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

theorem log_price (hp : 90 ≤ p) : log (9*p) ≤ 3/4*√p := by
  have hh : 0 < p := by linarith only [hp]
  have hu := log_le_sub_one_of_pos (show 0 < √p/10 by positivity)
  rw [log_div (by positivity) (by norm_num)] at hu
  have hv := log_le_log (by norm_num : (0:ℝ) < 3*10) (show (3:ℝ)*10 ≤ 32 by norm_num)
  rw [log_mul (by norm_num) (by norm_num)] at hv
  have hs : 93/10 ≤ √p := (le_sqrt (by norm_num) hh.le).mpr (by linarith only [hp])
  rw [show 9*p = (3*√p)^2 by rw [mul_pow,sq_sqrt hh.le]; ring,log_pow,Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity)]
  linarith only [hu,hv,hs,log_32]

theorem compare_log (hx : x ∈ levels) (hy : y ∈ levels) (hy' : 1/3 ≤ y)
    (ht : 0 < t) (hr : 3/2*(1-y) ≤ t*(1-x)) :
    2*(distance x-distance y) ≤ log t := by
  have hm := log_le_log (add_pos_of_pos_of_nonneg one_pos hx.1)
    (show 1+x ≤ 3/2*(1+y) by linarith only [hx.2,hy'])
  have hn := log_le_log (mul_pos (by norm_num) (sub_pos.mpr hy.2)) hr
  rw [log_mul (by norm_num) (by linarith only [hy'])] at hm
  rw [log_mul (by norm_num) (sub_pos.mpr hy.2).ne',
    log_mul ht.ne' (sub_pos.mpr hx.2).ne'] at hn
  rw [Reset.distance_log hx,Reset.distance_log hy]
  linarith only [hm,hn]

end LongRange

end PeriodicFronts
