module
public import Solutions.TrialWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure lower bound controls both tails by their length
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


theorem end_level (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ strip :=
  ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩

theorem end_actual (f : Shape) (hx : x ∈ Icc (0:ℝ) 1) :
    actualMass f (1-x) = 2 * ∫ y in Ico x 1, (1-y)*low f y := by
  rw [actualMass,reflect (low f) (sub_nonneg.mpr hx.2),sub_sub_cancel]

theorem end_trial (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    mass f w p (1-x) = 2 * ∫ y in Ico x 1, (1-y)*velocity f w y p := by
  rw [mass_eq _ _ _ (end_level hx),reflect (fun y => velocity f w y p) (sub_nonneg.mpr hx.2),
    sub_sub_cancel]

theorem end_size {F : ℝ → ℝ} (hi : IntegrableOn F levels) (h : ∀ x ∈ levels, F x ∈ Icc 0 M)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (2 * ∫ y in Ico x 1, F y) ∈ Icc 0 (2*((1-x)*M)) := by
  have hu : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have he := setIntegral_mono_on (hi.mono_set hu) (integrableOn_const (C := M) measure_Ico_lt_top.ne)
    measurableSet_Ico (fun _ hy => (h _ (hu hy)).2)
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr hx.2)] at he
  exact ⟨mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ico fun _ hy =>
    (h _ (hu hy)).1),mul_le_mul_of_nonneg_left he two_pos.le⟩

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem end_cont : ContinuousOn (fun y => actualMass f (1-y)) (Icc (0:ℝ) 1) := by
  have hi : IntegrableOn (fun y => (1-y)*low f y) (uIcc (1:ℝ) 0) volume := by
    rw [uIcc_of_ge zero_le_one,integrableOn_Icc_iff_integrableOn_Ico]
    exact low_int hf
  have hh := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_ge zero_le_one] at hh
  refine ((continuousOn_const (c := (2:ℝ))).mul hh.neg).congr ?_
  intro x hx
  change actualMass f (1-x) = 2 * -(∫ y in (1:ℝ)..x, (1-y)*low f y)
  rw [end_actual _ hx,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hx.2]

include hw

theorem low_weight (ha : 0 < a) (hl : ∀ y ∈ levels, a ≤ press f w y) (hx : x ∈ levels) :
    (1-x)*low f x ∈ Icc 0 (1/a) := by
  rw [← recover_low hf hw hx]
  exact ⟨mul_nonneg (sub_nonneg.mpr hx.2.le)
    (velocity_pos hf hw (levels_open hx) (press_pos hf hw hx)).le,
    (weight_bound hf hw (press_pos hf hw hx) hx).trans (one_div_le_one_div_of_le ha (hl _ hx))⟩

theorem tail_bound (ha : 0 < a) (hl : ∀ y ∈ levels, a ≤ press f w y)
    (hx : x ∈ Icc (0:ℝ) 1) :
    actualMass f (1-x) ∈ Icc 0 (2*((1-x)*(1/a))) := by
  rw [end_actual _ hx]
  exact end_size (low_int hf) (fun _ hy => low_weight hf hw ha hl hy) hx

theorem trial_bound (ha : 0 < a) (hp : a ≤ p) (hx : x ∈ Icc (0:ℝ) 1) :
    mass f w p (1-x) ∈ Icc 0 (2*((1-x)*(1/a))) := by
  rw [end_trial _ _ _ hx]
  have h := ha.trans_le hp
  exact end_size (weight_int hf hw h) (fun _ hy =>
    ⟨mul_nonneg (sub_nonneg.mpr hy.2.le) (velocity_pos hf hw (levels_open hy) h).le,
    (weight_bound hf hw h hy).trans (one_div_le_one_div_of_le ha hp)⟩) hx

end TrialFlow

end PeriodicFronts
