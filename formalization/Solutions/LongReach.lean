module
public import Solutions.LongRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A lower bound on the displacement from the mass and the position of the crossing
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

theorem displacement (ha : 44/100 ≤ a) (hu : a ≤ 45/100) (hv : 999/1000 ≤ z)
    (hz : z ≤ 1) (hs : 1 ≤ s) (he : a*s*z^2 ≤ (s-1)*(a+z*s)) :
    33/25 ≤ s := by
  by_contra! h
  have hp : 0 ≤ s := by linarith only [hs]
  have h₁ := mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hv 2)
    (by norm_num) (by linarith only [ha])
  have h₂ : a+z*s ≤ 177/100 := by
    linarith only [hu,mul_le_mul_of_nonneg_right hz hp,h]
  linarith only [mul_le_mul_of_nonneg_right h₁ hp,he,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs),h]

variable (h : Region d f w)
include h


theorem Region.mass : 44/100 ≤ scaledMass d := by
  linarith only [Observation.balance h.near,Observation.ratio_bounds.1,h.gap_bound]

theorem Region.crossing : 999/1000 ≤ f.z sLow := by
  linarith only [cap_exterior h.near h.valid,h.tiny]

theorem Region.reach : 33/25 ≤ Sweep.reach f := by
  have hi := Observation.lower h.near h.valid (right_mem_Icc.mpr (zero_le_one' ℝ))
  rw [Cubic.level_one] at hi
  exact displacement h.mass (scaled_upper h.near) h.crossing (h.valid.level low_band).2.le
    (Sweep.reach_ge h.valid) hi

theorem Region.tariff : JointMass.tariff f ≤ 1 := by
  unfold JointMass.tariff
  linarith only [Observation.reach_gap h.near h.valid,h.near.1]

theorem Region.scaled (hp : 11/6*distance (f.z sLow) ≤ p) :
    12/5*distance (f.z sLow) ≤ p*Sweep.reach f := by
  have ht : 0 < p := by linarith only [h.long,hp]
  linarith only [hp,h.long,mul_le_mul_of_nonneg_left h.reach ht.le]

end LongRange

end PeriodicFronts
