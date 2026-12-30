module
public import Solutions.UpperObserved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of the low inverse position with its chord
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

theorem chord (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (s : ℝ) :
    y * f.positionAt s x ≤ x * f.positionAt s y := by
  have hm {u v : ℝ} (hu : u ∈ levels) (hv : v ∈ Icc (0:ℝ) 1) : u*v ∈ levels :=
    ⟨mul_nonneg hu.1 hv.1,(mul_le_of_le_one_right hu.1 hv.2).trans_lt hu.2⟩
  have hi {u : ℝ} (hu : u ∈ levels) :
      IntervalIntegrable (fun t => f.evenSlope (u*t)) volume 0 1 :=
    (hf.slope_cont.comp ((continuousOn_const (c := u)).mul (continuousOn_id' _))
      (fun _ ht => levels_open (hm hu ht))).intervalIntegrable_of_Icc zero_le_one
  have h : (∫ v in (0:ℝ)..1, f.evenSlope (x*v)) ≤ ∫ v in (0:ℝ)..1, f.evenSlope (y*v) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hi hx) (hi hy)
    intro v hv
    rw [f.evenSlope_eq (hm hx hv),f.evenSlope_eq (hm hy hv)]
    exact hf.1.2.1 (hm hx hv) (hm hy hv) (mul_le_mul_of_nonneg_right hxy hv.1)
  rw [Shape.positionAt,hf.position s hx,hf.position s hy,
    shapePosition,shapePosition,anchored_scaled,anchored_scaled _ y]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hx.1 hy.1)]

theorem crossing_lower (hs : s ∈ band) :
    scaledMass d * f.z sLow ≤ (scaledMass d + f.z sLow * disp f s) * f.z s := by
  have he := hf.crossing hs
  rw [hf.position_change sLow s (hf.level hs)] at he
  have h := chord hf (hf.level hs) (hf.level low_band) (hf.z_anti low_band hs hs.1) sLow
  rw [hf.crossing low_band] at h
  have hw : 0 < width := Cubic.width_pos
  unfold scaledMass disp
  field_simp
  linarith only [h,congrArg (f.z sLow * ·) he]

theorem crossing_upper (hs : s ∈ band) :
    disp f s * f.z s ≤ scaledMass d := by
  have h := hf.crossing hs
  rw [hf.position_change sLow s (hf.level hs)] at h
  rw [disp,scaledMass,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [h,hf.position_nonneg low_band (hf.level hs)]) Cubic.width_pos.le

end Observation

end PeriodicFronts
