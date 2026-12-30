module
public import Solutions.EndExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The response is uniformly small at large scaled pressures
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

structure Distant (d : ℝ) (f : Shape) (w : ℝ → ℝ) (T : ℝ) extends Regime d f w where
  large : 100 ≤ T
  value : Stationary.distance (f.z sLow) = T^8

theorem small_parameter (hT : 100 ≤ T) : 0 < 1/T^10 ∧ 1/T^10 ≤ 1/2 := by
  have ht : 1 ≤ T := by linarith only [hT]
  have hl : 2 ≤ T^10 := by
    linarith only [show T ≤ T^10 from le_self_pow₀ ht (by decide),hT]
  exact ⟨one_div_pos.mpr (two_pos.trans_le hl),one_div_le_one_div_of_le two_pos hl⟩

variable (h : Distant d f w T)
include h

theorem Distant.one : 1 ≤ T := by linarith only [h.large]

theorem Distant.pos : 0 < T := zero_lt_one.trans_le h.one

theorem Distant.root : √(Stationary.distance (f.z sLow)) = T^4 := by
  rw [h.value,show T^8 = (T^4)^2 by ring,sqrt_sq (by positivity)]

theorem Distant.gain_high (hp : 0 < p) (hy : y ∈ levels) (hq : T^2 ≤ p*(1-y)) :
    T^2 ≤ gain f w (velocity f w y p) := by
  rw [gain,mean_velocity h.valid h.speed (levels_open hy) hp]
  exact (hq.trans (mul_le_mul_of_nonneg_left (Green.B_lower hy) hp.le)).trans
    (le_mul_of_one_le_right (mul_pos hp (B_pos (levels_open hy))).le (reach_ge h.valid))

theorem Distant.response_high (hp : 0 < p) (hy : y ∈ levels) (hq : T^2 ≤ p*(1-y)) :
    |(TrialFlow.trial d f w).response p y| ≤ (6/T^6) * (TrialFlow.trial d f w).Ni := by
  have hv := velocity_pos h.valid h.speed (levels_open hy) hp
  have hg := h.gain_high hp hy hq
  have he := tiny_product h.valid h.speed hv h.large hg
  obtain ⟨hu,hu'⟩ := small_parameter h.large
  obtain ⟨hv',hs⟩ := tiny_share h.valid h.speed hv hu hu' ((one_le_pow₀ h.one).trans hg) he
  have ht := h.pos
  refine (small_response h.valid h.speed h.regular hp hy hu hu' hv' hs).trans_eq ?_
  rw [h.root]
  field_simp

end EndGap

end PeriodicFronts
