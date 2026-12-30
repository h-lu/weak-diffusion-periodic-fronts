module
public import Solutions.LongRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Compact bounds on the crossing and the scaled gap at any positive maximum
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

def limit : ℝ := (8/3:ℝ)^4

theorem root (hx : limit ≤ X) : ∃ T : ℝ, 8/3 ≤ T ∧ X = T^4 := by
  have hx0 : 0 ≤ X := (by unfold limit; norm_num : 0 ≤ limit).trans hx
  have he : X = (√(√X))^4 := by
    rw [show (√(√X))^4 = ((√(√X))^2)^2 by ring,sq_sqrt (by positivity),sq_sqrt hx0]
  refine ⟨_,?_,he⟩
  by_contra! hh
  exact (pow_lt_pow_left₀ hh (sqrt_nonneg _) (by decide : 4 ≠ 0)).not_ge (hx.trans_eq he)

theorem bounded (hp : Recur.Peak d w G) : distance ((G 0).z sLow) < limit := by
  by_contra! he
  obtain ⟨_,hu,hx⟩ := root he
  exact exclude hp hu hx

theorem exp_bound (hx : X < limit) : exp (2*X) < 10^44 := by
  have hh : 2*X < 146*log 2 := by
    unfold limit at hx
    linarith only [Real.log_two_gt_d9,hx]
  have he := exp_lt_exp.mpr hh
  rw [show (146:ℝ) = (↑(146:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log two_pos] at he
  exact he.trans_le (by norm_num)

theorem length_bound (hp : Recur.Peak d w G) :
    1/10^44 < 1-(G 0).z sLow := by
  have hz := (hp.occurs.1 0).level low_band
  have he := mul_lt_mul_of_pos_right (exp_bound (bounded hp)) (sub_pos.mpr hz.2)
  rw [EndGap.exponential hz] at he
  rw [div_lt_iff₀ (by positivity)]
  linarith only [he,hz.1]

theorem compact (hp : Recur.Peak d w G) : 1/10^89 < gap d := by
  rcases le_or_gt (gap d) (1/2) with hg|hg
  · have he := pow_lt_pow_left₀ (length_bound hp) (by positivity) (by decide : 2 ≠ 0)
    linarith only [he,gap_lower hp.near (hp.occurs.1 0) hg]
  exact lt_trans (by norm_num) hg

end LongRange

end PeriodicFronts
