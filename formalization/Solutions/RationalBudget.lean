module
public import Solutions.RationalClip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An integral bound uniform in the upper endpoint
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

theorem flat (a c : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (he : p ≤ q) :
    (∫ x in p..q, clip a c k x) ≤ (q-p)*a := by
  refine (intervalIntegral.integral_mono_on he (clip_interval a c hk hp he)
    intervalIntegrable_const (g := fun _ => a) (fun _ _ => min_le_left _ _)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]

theorem decay (a : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hp : 0 < p) (he : p ≤ q) :
    k*(∫ x in p..q, clip a c k x) ≤ c*(40/11/blend (p*k)) := by
  have hh := intervalIntegral.integral_mono_on he (clip_interval a c hk.le hp.le he)
    ((interval hp he hk).const_mul c) (fun _ _ => min_le_right _ _)
  rw [intervalIntegral.integral_const_mul,integral hp he hk] at hh
  refine (mul_le_mul_of_nonneg_left hh hk.le).trans ?_
  have hv := remainder (mul_nonneg hp.le hk.le) (mul_le_mul_of_nonneg_right he hk.le)
  linarith only [mul_le_mul_of_nonneg_left hv hc]

theorem clip_total (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 < k) (ht : 0 < t) (hq : 0 ≤ q) :
    k*(∫ x in (0:ℝ)..q, clip a c k x) ≤ budget a c t := by
  have hu := div_pos ht hk
  have hv := mul_nonneg hc (div_nonneg (by norm_num : (0:ℝ) ≤ 40/11) (blend_pos ht.le).le)
  rw [budget]
  rcases le_total q (t/k) with he|he
  · have hi := mul_le_mul_of_nonneg_left (flat a c hk.le le_rfl hq) hk.le
    have hj := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp he) ha
    linarith only [hi,hj,hv]
  have h₁ := mul_le_mul_of_nonneg_left (flat a c hk.le le_rfl hu.le) hk.le
  have h₂ := decay a hc hk hu he
  rw [div_mul_cancel₀ _ hk.ne'] at h₂
  rw [sub_zero,mul_left_comm k,← mul_assoc,mul_comm k,div_mul_cancel₀ _ hk.ne'] at h₁
  rw [← intervalIntegral.integral_add_adjacent_intervals (clip_interval a c hk.le le_rfl hu.le)
    (clip_interval a c hk.le hu.le he)]
  linarith only [h₁,h₂]

end RationalResponse

end PeriodicFronts
