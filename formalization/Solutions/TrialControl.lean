module
public import Solutions.TrialHardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of the squared entropy by the two prescribed gradient norms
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

open Green

def densityGrad (f : Shape) (w : ℝ → ℝ) := square (endSlope (centeredPress f w))

theorem densityGrad_eq (hr : Regular f w) (hx : x ∈ Ioo (0:ℝ) 1) :
    densityGrad f w x = (1-x)^2 * deriv (press f w) x ^ 2 := by
  rw [densityGrad,square,endSlope,centered_grad hr (Ioo_subset_Ico_self hx),mirror_grad _ _ hx,
    mul_pow]

theorem inside_nonneg (d : ℝ) (f : Shape) (w : ℝ → ℝ) (hx : x ∈ levels) :
    0 ≤ (trial d f w).inside x :=
  add_nonneg (mul_nonneg (B_pos (levels_open hx)).le (sq_nonneg _)) (sq_nonneg _)

theorem inside_square (hf : f.Valid d) (w : ℝ → ℝ) : (trial d f w).Ni ^ 2 =
    ∫ x in Ico 0 (f.z sLow), (trial d f w).inside x :=
  Real.sq_sqrt (setIntegral_nonneg measurableSet_Ico
    (fun _ hx => inside_nonneg _ _ _ (short (hf.level low_band) hx)))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw hr

theorem inside_dominates :
    (∫ x in Ico 0 (f.z sLow), densityGrad f w x) ≤ (trial d f w).Ni ^ 2 := by
  have hz := hf.level low_band
  have hu : Ioo 0 (f.z sLow) ⊆ levels := Ioo_subset_Ico_self.trans (short hz)
  rw [inside_square hf,integral_Ico_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]
  refine setIntegral_mono_on ((pressure_hardy hf hw hr).1.mono_set hu)
    ((hr.inside_int hf hw).mono_set Ioo_subset_Ico_self) measurableSet_Ioo ?_
  intro x hx
  have hy := hu hx
  have hh := (mul_le_of_le_one_left (sub_nonneg.mpr hy.2.le) (sub_le_self 1 hy.1)).trans
    (B_lower hy)
  change densityGrad f w x ≤ (trial d f w).inside x
  rw [densityGrad_eq hr ⟨hx.1,hy.2⟩,Trial.inside,sq (1-x)]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

include hn

theorem exterior_dominates :
    (∫ x in Ico (f.z sLow) 1, densityGrad f w x) ≤ (trial d f w).No ^ 2 := by
  have hz := hf.level low_band
  have hu : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  rw [outside_square hn hf hw]
  refine setIntegral_mono_on ((pressure_hardy hf hw hr).1.mono_set hu)
    (outside_int hn hf hw hr) measurableSet_Ico ?_
  intro x hx
  change densityGrad f w x ≤ _
  rw [densityGrad_eq hr (outer_pos hn hf hx)]
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) (ratio_ge hn hz)) (sq_nonneg _)).trans
      (outside_lower hn hf hw hx)

theorem grad_dominates :
    (∫ x in levels, fluctuation f w x ^ 2) ≤
      4*((trial d f w).Ni^2+(trial d f w).No^2) := by
  apply (pressure_hardy hf hw hr).2.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [split_levels (hf.level low_band) (pressure_hardy hf hw hr).1]
  exact add_le_add (inside_dominates hf hw hr) (exterior_dominates hn hf hw hr)

theorem entropy_gradient (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ levels, press f w x ∈ Icc a b) :
    (trial d f w).H ^ 2 ≤ (4/penalty d a^2)*((trial d f w).Ni^2+(trial d f w).No^2) := by
  have hh := (entropy_square hn hf hw ha hb h).trans (grad_dominates hn hf hw hr)
  rw [mul_pow] at hh
  rwa [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (penalty_pos hn ha)),mul_comm]

end TrialFlow

end PeriodicFronts
