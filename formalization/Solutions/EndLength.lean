module
public import Solutions.EndRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparing two logarithmic distances by their remaining lengths
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem log_pair (hx : x ∈ levels) :
    0 ≤ 2*distance x + log (1-x) ∧ 2*distance x + log (1-x) ≤ 1 := by
  have hl := Real.log_nonneg (show 1 ≤ 1+x by linarith only [hx.1])
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith only [hx.1])
  rw [Reset.distance_log hx]
  constructor <;> linarith only [hl,hu,hx.2]

theorem log_compare (hx : x ∈ levels) (hy : y ∈ levels)
    (h : (1-x)^2 ≤ 40*(1-y)) :
    distance y ≤ 2*distance x + 21 := by
  have hp := sub_pos.mpr hx.2
  have hq := sub_pos.mpr hy.2
  have he := Real.log_le_log (sq_pos_of_pos hp) h
  rw [Real.log_pow,Real.log_mul (by norm_num) hq.ne',Nat.cast_ofNat] at he
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40),
    (log_pair hx).1,(log_pair hy).2]

theorem exponential (hx : x ∈ levels) :
    exp (2*distance x) * (1-x) = 1+x := by
  have hl : 0 < 1+x := by linarith only [hx.1]
  have hr := sub_pos.mpr hx.2
  rw [Reset.distance_log hx,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub,exp_log hl,exp_log hr,div_mul_cancel₀ _ hr.ne']

theorem gap_lower (hn : Near d) (hf : f.Valid d) (hg : gap d ≤ 1/2) :
    (1-f.z sLow)^2 ≤ 4*gap d :=
  (pow_le_pow_left₀ (sub_nonneg.mpr (hf.level low_band).2.le)
    (cap_exterior hn hf) 2).trans (cap_sq hn hg)

theorem cap_decay (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hg : gap d ≤ 1/2)
    (h : ∀ x ∈ levels, 1/5 ≤ press f w x) :
    exp (distance (f.z sLow)) * capLength d ≤ 9 := by
  have hz := hf.level low_band
  have hh := mul_le_mul_of_nonneg_left ((cap_sq hn hg).trans
    (mul_le_mul_of_nonneg_left (gap_le hf hw h) (by norm_num)))
    (exp_pos (2*distance (f.z sLow))).le
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,← two_mul]
  linarith only [hh,exponential hz,hz.2]

end EndGap

end PeriodicFronts
