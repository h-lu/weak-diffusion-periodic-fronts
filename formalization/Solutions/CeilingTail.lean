module
public import Solutions.CeilingVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior and exterior inequalities for the lowest observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem tail_weight (hz : z ∈ levels) :
    IntegrableOn (fun x => 1-x) (Ico z 1) ∧
    (∫ x in Ico z 1, (1-x)) = (1-z)^2/2 := by
  refine ⟨(continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self,?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

theorem mass_upper (ho : Occurs d G) (hl : floorS d < sLow) (hw : Speed w) (t : ℝ) :
    sLow-floorS d ≤ 2*bound d*(log 2 - log (1+(G t).z sLow)) -
      (1-(G t).z sLow)^2 * width := by
  have hf := ho.1 t
  have hz := hf.level low_band
  have hi : Ico ((G t).z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  obtain ⟨hi₁,he₁⟩ := log_integral hz
  obtain ⟨hi₂,he₂⟩ := tail_weight hz
  have he := setIntegral_mono_on ((hf.vel_integrable sLow).mono_set hi)
    ((hi₁.const_mul (bound d)).sub (hi₂.mul_const width)) measurableSet_Ico
    (fun _ hx => low_weighted ho hl hw t (hi hx))
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi₁.const_mul _) (hi₂.mul_const _),
    integral_const_mul,integral_mul_const,he₁,he₂] at he
  rw [hf.outside_eq low_band]
  linarith only [he]

variable (hf : f.Valid d)
include hf

theorem mass_lower (hs : s ∈ band) :
    (1-f.z s)^2 * f.vel s (f.z s) ≤ s-floorS d := by
  have hz := hf.level hs
  have hi : Ico (f.z s) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  obtain ⟨hh,he⟩ := tail_weight hz
  have ha := setIntegral_mono_on (hh.mul_const (f.vel s (f.z s)))
    ((hf.vel_integrable s).mono_set hi) measurableSet_Ico (fun y hy =>
      mul_le_mul_of_nonneg_left (add_le_add_left (hf.1.2.1 hz (hi hy) hy.1) _)
        (sub_nonneg.mpr hy.2.le))
  rw [integral_mul_const,he] at ha
  rw [hf.outside_eq hs]
  linarith only [ha]

theorem inside (hs : s ∈ band) : |d| ≤ f.z s * f.vel s (f.z s) := by
  have hz := hf.level hs
  have hi := level_between zero_level hz
  have he := intervalIntegral.integral_mono_on (μ := volume) hz.1
    (((hf.vel_cont s).mono hi).intervalIntegrable_of_Icc hz.1)
    (intervalIntegrable_const (c := f.vel s (f.z s))) (fun y hy =>
      add_le_add_left (hf.1.2.1 (hi hy) hz hy.2) _)
  rw [← Shape.position_integral _ _ hz,hf.crossing hs,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at he
  exact he

theorem mass_radius (hs : s ∈ band) :
    |d| * (1-f.z s)^2 ≤ (s-floorS d) * f.z s := by
  linarith only [mul_le_mul_of_nonneg_right (inside hf hs) (sq_nonneg (1-f.z s)),
    mul_le_mul_of_nonneg_right (mass_lower hf hs) (hf.level hs).1]

end Ceiling

end PeriodicFronts
