module
public import Solutions.ObservationPairTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Locating the high crossing uniformly in mass and displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem expand_floor (hu : 0 < u) (he : u ≤ z)
    (ha : 0 ≤ a) (ha' : a ≤ m) (hb : t ≤ b)
    (hl : 0 ≤ l) (hl' : l ≤ u) (hk : l*(a+u*b) ≤ a*u) :
    l*(m+z*t) ≤ m*z := by
  have hs : l*b ≤ a := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [hk,mul_nonneg hl ha]
  linarith only [hk,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (hl'.trans he)),
    mul_le_mul_of_nonneg_left hb (mul_nonneg hl (hu.le.trans he))]

theorem high_floor (hn : Near d) (hf : f.Valid d)
    (hu : 0 < u) (he : u ≤ f.z sLow)
    (ha : 0 ≤ a) (ha' : a ≤ scaledMass d) (hb : Sweep.reach f ≤ b)
    (hl : 0 ≤ l) (hl' : l ≤ u) (hk : l*(a+u*b) ≤ a*u) : l ≤ f.z sHigh := by
  have hy := Observation.crossing_lower hf high_band
  change scaledMass d * f.z sLow ≤
    (scaledMass d + f.z sLow * Sweep.reach f) * f.z sHigh at hy
  have hp := add_pos_of_pos_of_nonneg (scaled_pos hn)
    (mul_nonneg (hf.level low_band).1 (Sweep.reach_pos hf).le)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_comm _ l]
  exact (expand_floor hu he ha ha' hb hl hl' hk).trans hy

theorem high_upper (hn : Near d) (hf : f.Valid d) (hz : f.z sLow ≤ z)
    (hr : z ≤ r ∨ 45/100 ≤ r) : f.z sHigh ≤ r := by
  rcases hr with h|h
  · exact (hf.z_anti low_band high_band high_band.1).trans (hz.trans h)
  have hh := Observation.crossing_upper hf high_band
  change Sweep.reach f*f.z sHigh ≤ scaledMass d at hh
  exact (le_mul_of_one_le_left (hf.level high_band).1 (Sweep.reach_ge hf)).trans
    (hh.trans ((EndGap.scaled_upper hn).trans h))

end ObservationRate

end PeriodicFronts
