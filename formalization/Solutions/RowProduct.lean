module
public import Solutions.ResetContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Product integrals for the signed reset and an unbounded source
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open LevelTransition
local notation "lv" => volume.restrict (Ico (0:ℝ) 1)

variable {D : ℝ} {g v : ℝ → ℝ} {S : Set ℝ} {P : ℝ → ℝ → ℝ}

theorem weighted_row_integrable (hc : ContinuousOn v levels) (hg : ContinuousOn g levels)
    (hb : ∀ x ∈ levels, 0 ≤ v x ∧ v x ≤ D*(1-x))
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    IntegrableOn (fun x => v x * g x) levels := by
  refine (hi.abs.const_mul D).mono' ((hc.mul hg).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_level] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb x hx).1,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hx.2.le),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x hx).2 (abs_nonneg _)

/-- Only the first moment of the source is needed. The other factor can be
a signed density on the closed observation interval or on the level interval. -/
theorem weighted_product (hS : MeasurableSet S) (hv : IntegrableOn v S)
    (hc : ContinuousOn (Function.uncurry P) (S ×ˢ levels))
    (hb : ∀ y ∈ S, ∀ x ∈ levels, 0 ≤ P y x ∧ P y x ≤ D*(1-x))
    (hg : ContinuousOn g levels) (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    Integrable (Function.uncurry fun y x => v y * (P y x * g x))
      ((volume.restrict S).prod lv) := by
  have hp : AEStronglyMeasurable (Function.uncurry P) ((volume.restrict S).prod lv) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (hS.prod measurableSet_Ico)
  have hg' : AEStronglyMeasurable g lv := hg.aestronglyMeasurable measurableSet_Ico
  have hv' : Integrable v (volume.restrict S) := hv
  have hi' : Integrable (fun x => (1-x)*g x) lv := hi
  refine (hv'.abs.mul_prod (hi'.abs.const_mul D)).mono'
    (hv'.aestronglyMeasurable.comp_fst.mul (hp.mul hg'.comp_snd)) ?_
  have ha : ∀ᵐ p ∂((volume.restrict S).prod lv), p.1 ∈ S ∧ p.2 ∈ levels := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hS.prod measurableSet_Ico)
  filter_upwards [ha] with p hx
  obtain ⟨h₁,h₂⟩ := hb p.1 hx.1 p.2 hx.2
  dsimp only [Function.uncurry,Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h₁,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hx.2.2.le)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_eq
    (mul_assoc _ _ _)) (abs_nonneg _)

variable (hf : f.Valid d)
include hf

theorem obs_source (ht : t ∈ Icc (0:ℝ) 1) (hg : ContinuousOn g levels)
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    IntegrableOn (fun x => obs f x t * g x) levels :=
  weighted_row_integrable (D := 2/B (f.z sLow)) (Green.cont _).continuousOn hg
    (fun _ hx => ⟨K_nonneg (Z_mem hf ht) hx,kernel_dom hf ht hx⟩) hi

variable (hw : Speed w)
include hw

theorem obs_product (hy : y ∈ levels) (hg : ContinuousOn g levels)
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    Integrable (Function.uncurry fun t x => coeff f w y t * (obs f x t * g x))
      ((volume.restrict (Icc 0 1)).prod lv) :=
  weighted_product (D := 2/B (f.z sLow)) (P := fun t x => obs f x t)
    measurableSet_Icc (coeff_integrable hf hw hy) (obs_joint hf)
    (fun _ ht _ hx => ⟨K_nonneg (Z_mem hf ht) hx,kernel_dom hf ht hx⟩) hg hi

theorem Q_product (hn : Near d) (hv : IntegrableOn v levels) (hg : ContinuousOn g levels)
    (hi : IntegrableOn (fun x => (1-x)*g x) levels) :
    Integrable (Function.uncurry fun y x => v y * (Q f w y x * g x)) ((lv).prod lv) :=
  weighted_product (D := 4/B (f.z sLow)) measurableSet_Ico hv (Q_cont hf hw)
    (fun _ hy _ hx => ⟨Q_nonneg hf hw hn hy hx,Q_upper hf hw hy hx⟩) hg hi

end Reset

end PeriodicFronts
