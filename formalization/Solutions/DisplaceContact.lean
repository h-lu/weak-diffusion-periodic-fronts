module
public import Solutions.DisplaceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized displacement at a variable observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Observation
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d)
include hf

theorem upper_test (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    disp f (Cubic.level t) - t ≤ disp f (Cubic.level t)*x^2 + 2*scaledMass d*(1-x) := by
  have hs := Cubic.level_mem ht
  have hz := hf.level low_band
  have hw : 0 < width := Cubic.width_pos
  have he : Cubic.level t - sLow = t*width := by
    change sLow + t*width - sLow = _
    ring
  rcases le_total x (f.z sLow) with h|h
  · have hi : x ∈ levels := ⟨hx.1,h.trans_lt hz.2⟩
    have hc := cost_decrease hf hi hz h
    have hu := (hf.2.2 _ hs x hi).2.1
    unfold disp scaledMass
    field_simp
    have ha := hf.active low_band
    unfold B at hu hc ha
    linarith only [ha,hc,hu,he,
      mul_nonneg (abs_nonneg d) (sub_nonneg.mpr hz.2.le)]
  have hn := disp_nonneg hf hs
  have hl := (hf.shift_bounds low_band hs).1
  have hg : B (f.z sLow) * disp f (Cubic.level t) ≤ t := by
    rw [disp,← mul_div_assoc,div_le_iff₀ hw,← he]
    exact hl
  unfold B at hg
  linarith only [hg,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 h 2) hn,
    mul_nonneg (show 0 ≤ scaledMass d from div_nonneg (abs_nonneg d) hw.le) (sub_nonneg.mpr hx.2)]

theorem lower_contact (ht : t ∈ Icc (0:ℝ) 1) :
    f.z sLow * disp f (Cubic.level t) * (f.z (Cubic.level t))^2 +
      scaledMass d * (f.z sLow - f.z (Cubic.level t))^2 ≤
      f.z sLow * (disp f (Cubic.level t) - t) := by
  have hs := Cubic.level_mem ht
  have hc := cost_chord hf (hf.level hs) (hf.z_anti low_band hs hs.1)
  have hu := hf.active hs
  have hw : 0 < width := Cubic.width_pos
  have he : Cubic.level t - sLow = t*width := by
    change sLow + t*width - sLow = _
    ring
  unfold disp scaledMass
  field_simp
  have ha := hf.active low_band
  unfold B at hc hu ha
  linarith only [hc,congrArg (f.z sLow * ·) hu,congrArg (f.z sLow * ·) ha,
    congrArg (f.z sLow * ·) he]

end Observation

end PeriodicFronts
