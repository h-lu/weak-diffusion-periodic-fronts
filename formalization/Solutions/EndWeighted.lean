module
public import Solutions.EndSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform estimates with the same spatial weight on each pressure segment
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

def density (T y : ℝ) := 32 / (1+T^6*(1-y))

theorem density_positive (T : ℝ) (hy : y ≤ 1) : 0 < density T y := by
  have := sub_nonneg.mpr hy
  unfold density
  positivity

theorem threshold_mul (hy : y < 1) (T : ℝ) :
    T^6*(1-y)*(T^2/(1-y)) = T^8 := by
  have := sub_pos.mpr hy
  field_simp

variable (h : Distant d f w T)
include h

theorem Distant.weighted_low (hy : y ∈ levels) (hp : 0 < p) :
    |(1+T^6*(1-y))*(TrialFlow.trial d f w).response p y| ≤
      (12+T^6*(1-y))*(TrialFlow.trial d f w).Ni := by
  have ht := sub_nonneg.mpr hy.2.le
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+T^6*(1-y))]
  exact mul_le_mul (by linarith only)
    (response_le h.near h.valid h.speed h.regular hp hy) (abs_nonneg _) (by positivity)

theorem Distant.weighted_high (hy : y ∈ levels) (hp : T^2/(1-y) ≤ p) :
    |(1+T^6*(1-y))*(TrialFlow.trial d f w).response p y| ≤
      12*(TrialFlow.trial d f w).Ni := by
  have ht := h.pos
  have hn := sub_pos.mpr hy.2
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have he := h.response_high hp0 hy ((div_le_iff₀ hn).mp hp)
  have hu : (1+T^6*(1-y))*(6/T^6) ≤ 12 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ h.one (n := 6),mul_nonneg (pow_nonneg ht.le 6) hy.1]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+T^6*(1-y))]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (TraceCost.Ni_nonneg _ _ _)

end EndGap

end PeriodicFronts
