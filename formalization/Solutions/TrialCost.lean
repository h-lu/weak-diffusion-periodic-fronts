module
public import Solutions.TrialTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integral of the exterior trace cost and the precise coefficient in the boundary term
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def price (d z x : ℝ) := capLength d / ((1+z)^2*(1-z)) * (x-z)

def edgeCost (d z : ℝ) := sqrt (capLength d * (1-z) / 2) / (1+z)

theorem Eo_eq (d : ℝ) (f : Shape) (w : ℝ → ℝ) :
    (trial d f w).Eo = edgeCost d (f.z sLow) := by
  unfold Trial.Eo edgeCost
  rw [show 2 - (1 - (trial d f w).z) = 1+(trial d f w).z by ring]
  rfl

theorem price_int (d z : ℝ) : IntegrableOn (price d z) (Ico z 1) :=
  (continuous_const.mul (continuous_id'.sub continuous_const)).integrableOn_Icc.mono_set
    Ico_subset_Icc_self

variable (hn : Near d) (hz : z ∈ levels)
include hn hz

theorem edgeCost_pos : 0 < edgeCost d z :=
  div_pos (sqrt_pos.mpr (div_pos (mul_pos (cap_spec hn).1.1 (sub_pos.mpr hz.2)) two_pos))
    (add_pos_of_pos_of_nonneg one_pos hz.1)

theorem edgeCost_upper : edgeCost d z ≤ 1 / sqrt 2 := by
  have hu := mul_le_one₀ (cap_spec hn).1.2.le (sub_nonneg.mpr hz.2.le) (sub_le_self 1 hz.1)
  have he : capLength d * (1-z) / 2 ≤ 1/2 := by linarith only [hu]
  exact (div_le_self (sqrt_nonneg _) (le_add_of_nonneg_right hz.1)).trans
    ((sqrt_le_sqrt he).trans_eq (by rw [Real.sqrt_div zero_le_one,sqrt_one]))

theorem price_integral : (∫ x in Ico z 1, price d z x) = edgeCost d z ^ 2 := by
  have hr := sub_pos.mpr hz.2
  have hp := (cap_spec hn).1.1
  have ha := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 from one_pos) hz.1
  unfold price edgeCost
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,
    smul_eq_mul,div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem price_bound (hx : x ∈ Ico z 1) (he : ratio d z*u^2 ≤ (reach x-reach z)*v^2) :
    (1-x)*u^2 ≤ (1+z)*(price d z x*v^2) := by
  have hr := sub_pos.mpr hz.2
  have hy := sub_pos.mpr hx.2
  have hp := (cap_spec hn).1.1
  have ha := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 from one_pos) hz.1
  have hu := ratio_pos hn hz
  apply le_of_mul_le_mul_left _ hu
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he hy.le).trans_eq ?_
  rw [reach_sub hx.2 hz.2,price,ratio]
  field_simp

omit hn hz in
theorem edge_young (hx : x ∈ Ico z 1) (hz : z ∈ levels) (hp : p ∈ Ioc (0:ℝ) 1)
    (he : (1-x)*u^2 ≤ (1+z)*T) (a v : ℝ) :
    2*a*(p*(1-x)*u*v) ≤ a^2*(p*B x*v^2)+T := by
  have hy := sub_pos.mpr hx.2
  have ha := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 from one_pos) hz.1
  have hr : p*((1-x)*u^2) ≤ (1+z)*T :=
    (mul_le_of_le_one_left (mul_nonneg hy.le (sq_nonneg _)) hp.2).trans he
  have hs := mul_nonneg (mul_nonneg hp.1.le hy.le) (sq_nonneg (a*v*(1+z)-u))
  have ht := mul_nonneg (mul_nonneg (mul_nonneg hp.1.le hy.le) (sub_nonneg.mpr hx.1))
    (mul_nonneg ha.le (sq_nonneg (a*v)))
  apply le_of_mul_le_mul_left _ ha
  rw [Green.B_split]
  linarith only [hr,hs,ht]

end TrialFlow

end PeriodicFronts
