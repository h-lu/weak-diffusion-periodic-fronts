module
public import Solutions.RationalSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Splitting the spatial integral where the reciprocal estimate meets the uniform bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem spatial {F : ℝ → ℝ} (hz : z ∈ levels) (hx : x ∈ Icc 0 z)
    (hi : IntegrableOn F (Ico 0 z))
    (hs : ∀ y ∈ Ico 0 z, B y * |F y| ≤ v)
    (ht : ∀ y ∈ Ico 0 z, |F y| ≤ u) :
    |∫ y in Ico 0 z, F y| ≤ distance x * v + (z-x)*u := by
  have ha : Ico 0 x ⊆ Ico 0 z := Ico_subset_Ico_right hx.2
  have hb : Ico x z ⊆ Ico 0 z := Ico_subset_Ico_left hx.1
  have hv := shorter hz hx
  have hj := (hi.mono_set ha).abs
  have hk := (hi.mono_set hb).abs
  refine abs_integral_le_integral_abs.trans ?_
  rw [← Ico_union_Ico_eq_Ico hx.1 hx.2,setIntegral_union Ico_disjoint_Ico_same
    measurableSet_Ico hj hk]
  apply add_le_add
  · refine (setIntegral_mono_on hj ((EndGap.reciprocal_int hv).mul_const v)
      measurableSet_Ico ?_).trans_eq ?_
    · intro y hy
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (B_pos (levels_open (TrialFlow.short hz (ha hy)))),
        mul_comm]
      exact hs _ (ha hy)
    rw [integral_mul_const,EndGap.reciprocal_eq hv]
  refine (setIntegral_mono_on hk (integrableOn_const (C := u) measure_Ico_lt_top.ne)
    measurableSet_Ico (fun _ hy => ht _ (hb hy))).trans_eq ?_
  rw [setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hx.2),smul_eq_mul]

end RationalResponse

end PeriodicFronts
