module
public import Solutions.ShortPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two crossing distances on a short interior interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d)
include hn hf

theorem reach (hg : 6/5 ≤ gap d) : Sweep.reach f ≤ 131/100 := by
  linarith only [Observation.reach_gap hn hf,hg]

theorem high_location (hz : f.z sLow ≤ 1/10) :
    9/50 * f.z sLow ≤ f.z sHigh := by
  have ha : 31/1000 ≤ scaledMass d := by
    linarith only [Observation.balance hn,Observation.ratio_bounds.1,hn.2]
  have hm := scaled_pos hn
  have hl := (hf.level low_band).1
  have hd := mul_le_mul hz (reach hn hf (gap_floor hn hf hz)) (Sweep.reach_pos hf).le
    (by norm_num)
  have ht := Observation.crossing_lower hf high_band
  change scaledMass d * f.z sLow ≤
    (scaledMass d + f.z sLow * Sweep.reach f) * f.z sHigh at ht
  have he : (scaledMass d + f.z sLow * Sweep.reach f) * (9/50) ≤ scaledMass d := by
    linarith only [ha,hd]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hm
    (mul_nonneg hl (Sweep.reach_pos hf).le))
  exact (mul_assoc _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_right he hl).trans ht)

omit hn in
theorem curvature (hz : f.z sLow ≤ 1/10) : 99/100 ≤ B (f.z sLow) := by
  rw [B]
  linarith only [pow_le_pow_left₀ (hf.level low_band).1 hz 2]

omit hn in
theorem short_distance (hz : f.z sLow ≤ 1/10) :
    √(Stationary.distance (f.z sLow)) ≤ 8/25 := by
  have he := Reset.distance_difference zero_level (hf.level low_band) (hf.level low_band).1
  rw [Radial.distance_zero,sub_zero,sub_zero] at he
  refine sqrt_le_iff.mpr ⟨by norm_num,he.trans ?_⟩
  rw [div_le_iff₀ (B_pos (levels_open (hf.level low_band)))]
  linarith only [hz,curvature hf hz]

theorem short_span (hz : f.z sLow ≤ 1/10) : TraceCost.span f ≤ 83/1000 := by
  have he := Reset.distance_difference (hf.level high_band) (hf.level low_band)
    (hf.z_anti low_band high_band high_band.1)
  refine he.trans ?_
  rw [div_le_iff₀ (B_pos (levels_open (hf.level low_band)))]
  linarith only [hz,high_location hn hf hz,curvature hf hz]

theorem short_ceiling (hz : f.z sLow ≤ 1/10) : TraceCost.ceiling f ≤ 23/100 := by
  have hh : √(TraceCost.span f) ≤ 29/100 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [short_span hn hf hz]⟩
  rw [TraceCost.ceiling]
  apply min_le_of_right_le
  linarith only [hh,min_le_right (8/100:ℝ) (239/1000*√(TraceCost.span f))]

end ShortCrossing

end PeriodicFronts
