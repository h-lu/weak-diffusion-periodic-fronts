module
public import Solutions.EndAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Large pressure yields small velocity and small mean share
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem exp_major (hT : 100 ≤ T) (hq : T^2 ≤ q) :
    1 + q*T^30 ≤ exp (5/6*q) := by
  have ht : 1 ≤ T := by linarith only [hT]
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := (sq_nonneg T).trans hq
  have he : T^31 ≤ exp (q/2) := by
    rw [← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_pow,Real.log_exp,
      Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos ht0,hT,
      mul_le_mul_of_nonneg_left hT ht0.le,hq]
  have ha := add_one_le_exp (q/3)
  have hb : q+1 ≤ (q/3+1)*T := by
    linarith only [mul_le_mul_of_nonneg_left hT hq0,hT,hq0]
  calc
    1 + q*T^30 ≤ (q+1)*T^30 := by linarith only [one_le_pow₀ ht (n := 30)]
    _ ≤ (q/3+1)*T^31 := by
      rw [show T^31 = T*T^30 by ring,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ exp (q/3) * exp (q/2) := mul_le_mul ha he (by positivity) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem tiny_product (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hT : 100 ≤ T) (hq : T^2 ≤ gain f w v) :
    v / Sweep.reach f * gain f w v ≤ (1/T^10)^3 := by
  have ht : 0 < T := by linarith only [hT]
  have hd := reach_pos hf
  have hl : 5/6 * gain f w v ≤ ell f v := by linarith only [gain_linear hf hw hv]
  have he := (exp_major hT hq).trans (exp_le_exp.mpr hl)
  rw [exp_ell hf hv,le_div_iff₀ hv] at he
  rw [div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,div_le_div_iff₀ hd (by positivity)]
  norm_num
  linarith only [he]

theorem tiny_share (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
    (hu : 0 < u) (hu' : u ≤ 1/2) (hq : 1 ≤ gain f w v)
    (he : v / Sweep.reach f * gain f w v ≤ u^3) :
    v / Sweep.reach f ≤ u^3 ∧ share f w v ≤ 2*u := by
  have hh := div_pos hv (reach_pos hf)
  have hl := (le_mul_of_one_le_right hh.le hq).trans he
  have hm : u^3 ≤ u := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hu.le (pow_le_one₀ hu.le (by linarith only [hu']))
  refine ⟨hl,?_⟩
  rw [share_formula hf hw hv]
  have hc : 1+v/Sweep.reach f ≤ 2 := by linarith only [hl,hm,hu']
  linarith only [mul_le_mul hc (he.trans hm)
    (mul_nonneg hh.le (zero_le_one.trans hq)) (by norm_num),hh]

end EndGap

end PeriodicFronts
