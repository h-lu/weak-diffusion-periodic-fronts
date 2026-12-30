module
public import Solutions.HighZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass, observation and displacement constants for the long interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem displacement (ha : 447/1000 ≤ a) (hu : a ≤ 449/1000) (hv : 999/1000 ≤ z)
    (hz : z ≤ 1) (hs : 1 ≤ s) (he : a*s*z^2 ≤ (s-1)*(a+z*s)) :
    133/100 ≤ s := by
  by_contra! h
  have hp : 0 ≤ s := by linarith only [hs]
  have h₁ := mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hv 2)
    (by norm_num) (by linarith only [ha])
  have h₂ : a+z*s ≤ 1779/1000 := by
    linarith only [hu,mul_le_mul_of_nonneg_right hz hp,h]
  linarith only [mul_le_mul_of_nonneg_right h₁ hp,he,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs),h]

variable (h : Zone d f w)
include h

theorem Zone.crossing : 99998/100000 ≤ f.z sLow := by
  linarith only [short (h.valid.level low_band) h.far]

theorem Zone.small : gap d ≤ 1/30000 := by
  linarith only [h.size,short (h.valid.level low_band) h.far]

theorem Zone.decay : distance (f.z sLow)^2*gap d ≤ 3/2500 := by
  linarith only [length (h.valid.level low_band) h.far,
    mul_le_mul_of_nonneg_left h.size (sq_nonneg (distance (f.z sLow)))]

theorem Zone.mass : scaledMass d ∈ Icc (447/1000:ℝ) (449/1000) := by
  constructor <;> linarith only [Observation.balance h.near,Observation.ratio_bounds.1,
    Observation.ratio_bounds.2,h.near.1,h.small]

theorem Zone.ceiling : Ceiling.scaled d ∈ Icc (5/2:ℝ) (2531/1000) := by
  rw [Observation.ceiling h.near]
  constructor <;> linarith only [Observation.ratio_bounds.1,Observation.ratio_bounds.2,
    h.near.1,h.small]

theorem Zone.reach : 133/100 ≤ Sweep.reach f := by
  have hi := Observation.lower h.near h.valid (right_mem_Icc.mpr (zero_le_one' ℝ))
  rw [Cubic.level_one] at hi
  exact displacement h.mass.1 h.mass.2 (by linarith only [h.crossing])
    (h.valid.level low_band).2.le (Sweep.reach_ge h.valid) hi

theorem Zone.tariff : JointMass.tariff f ≤ 1 := by
  unfold JointMass.tariff
  linarith only [Observation.reach_gap h.near h.valid,h.near.1]

theorem Zone.rho_sq : capLength d^2 ≤ 56/25*gap d := by
  have hi : scaledMass d * capLength d ^ 2 = gap d * (1-capLength d) := (cap_spec h.near).2
  linarith only [hi,mul_le_mul_of_nonneg_right h.mass.1 (sq_nonneg (capLength d)),
    mul_pos h.near.1 (cap_spec h.near).1.1,h.near.1]

theorem Zone.rho : capLength d ≤ 9/1000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [h.rho_sq,h.small]

end HighZone

end PeriodicFronts
