module
public import Solutions.JointExterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Three costs paid by one weighted pressure deviation on the exterior
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem debit_int : IntegrableOn (debit d f w) (Ico (f.z sLow) 1) := by
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left (hf.level low_band).1
  have ha := (low_int hf).mono_set hi
  have hb := (weight_int hf hw (project_pos hf hw)).mono_set hi
  exact ((ha.sub hb).const_mul _).add (ha.const_mul _)

theorem debit_identity :
    let P := project d f w
    2 * (∫ x in Ico (f.z sLow) 1, debit d f w x) =
      P * (orientation P (center d f w) * (gap d - mass f w P (1-f.z sLow))) +
        gap d * increment d f w := by
  have hz := hf.level low_band
  have hi : Ico (f.z sLow) 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have ha := (low_int hf).mono_set hi
  have hb := (weight_int hf hw (project_pos hf hw)).mono_set hi
  dsimp only
  unfold debit
  have hj := integral_add ((ha.sub hb).const_mul
    (orientation (project d f w) (center d f w) * project d f w)) (ha.const_mul (increment d f w))
  simp only [Pi.sub_apply] at hj
  rw [hj,integral_const_mul,
    integral_const_mul,integral_sub ha hb,← actual_outside hf,actual_level _ hz,
    mass_level _ _ _ (levels_open hz)]
  ring

include hn

theorem total_bound (hne : project d f w ≠ center d f w) {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ico (f.z sLow) 1))
    (h : ∀ x ∈ Ico (f.z sLow) 1, density f x * CutCost.pressDist f w x ≤ F x) :
    total d f w ≤ 2 * ∫ x in Ico (f.z sLow) 1, F x := by
  have hu := setIntegral_mono_on (debit_int hf hw) hi measurableSet_Ico
    (fun x hx => (point_debit hf hw hne (outer_mem hf hx)).trans (h x hx))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu two_pos.le)
  rw [debit_identity hf hw,total]
  exact add_le_add (joint_bound hn hf hw hne) le_rfl

theorem total_const (hr : Regular f w) (hne : project d f w ≠ center d f w)
    (hC : 0 ≤ C) (h : ∀ x ∈ Ico (f.z sLow) 1, density f x ≤ C) :
    total d f w ≤ 2*C * √((1-f.z sLow)/ratio d (f.z sLow)) * (TrialFlow.trial d f w).No := by
  have he := total_bound hn hf hw hne ((CutCost.dist_int hf hw).const_mul C)
    (fun x hx => mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _))
  rw [integral_const_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left (CutCost.dist_norm hn hf hw hr) hC]

end JointMass

end PeriodicFronts
