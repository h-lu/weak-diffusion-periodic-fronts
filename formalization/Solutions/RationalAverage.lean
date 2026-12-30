module
public import Solutions.RationalBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds at either endpoint for the average of a decreasing majorant
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem average_right {F : ℝ → ℝ} (hp : 0 ≤ p) (he : p ≤ q)
    (h : AntitoneOn F (Ici 0)) (hi : IntervalIntegrable F volume 0 p)
    (hj : IntervalIntegrable F volume p q) :
    q*(∫ x in p..q, F x) ≤ (q-p)*(∫ x in (0:ℝ)..q, F x) := by
  have hu := intervalIntegral.integral_mono_on hp intervalIntegrable_const hi
    (f := fun _ => F p) (fun _ hx => h hx.1 hp hx.2)
  have hv := intervalIntegral.integral_mono_on he hj intervalIntegrable_const
    (g := fun _ => F p) (fun _ hx => h hp (hp.trans hx.1) hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hu
  rw [intervalIntegral.integral_const,smul_eq_mul] at hv
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left hv hp]

theorem average_ordered {F : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : 0 < k) (ht : 0 < t) (hp : 0 < p) (he : p ≤ q) (hM : 0 ≤ M)
    (hi : IntervalIntegrable F volume p q)
    (h : ∀ x ∈ Icc p q, |F x| ≤ clip a c k x * M) :
    q*k*|∫ x in p..q, F x| ≤ (q-p)*budget a c t*M := by
  have hj := clip_interval a c hk.le hp.le he
  have hv := (intervalIntegral.abs_integral_le_integral_abs he).trans
    (intervalIntegral.integral_mono_on he hi.abs (hj.mul_const M) h)
  rw [intervalIntegral.integral_mul_const] at hv
  have hw := average_right hp.le he (clip_anti a hc hk.le)
    (clip_interval a c hk.le le_rfl hp.le) hj
  have hu := clip_total ha hc hk ht (hp.le.trans he)
  have hq := hp.trans_le he
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg hq.le hk.le)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hM
  linarith only [mul_le_mul_of_nonneg_left hw hk.le,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]

theorem average_oriented {F : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : 0 < k) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M)
    (hi : IntervalIntegrable F volume p q)
    (h : ∀ x ∈ uIcc p q, |F x| ≤ clip a c k x * M) :
    p*k*|∫ x in p..q, F x| ≤ |q-p| * budget a c t*M := by
  rcases le_total p q with he|he
  · rw [uIcc_of_le he] at h
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hk.le)
      (abs_nonneg _)).trans (average_ordered ha hc hk ht hp he hM hi h)
  rw [uIcc_comm,uIcc_of_le he] at h
  rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
  exact average_ordered ha hc hk ht hq he hM hi.symm h

end RationalResponse

end PeriodicFronts
