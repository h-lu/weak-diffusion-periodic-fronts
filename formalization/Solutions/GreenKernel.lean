module
public import Solutions.ShapeClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact normalization and order of the Green kernel in the observation variable
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

theorem B_split (x : ℝ) : B x = (1-x)*(1+x) := by unfold B; ring

theorem B_lower (hx : x ∈ levels) : 1-x ≤ B x := by
  rw [B_split]
  exact le_mul_of_one_le_right (sub_nonneg.mpr hx.2.le) (le_add_of_nonneg_right hx.1)

theorem B_upper (hx : x ∈ levels) : B x ≤ 2*(1-x) := by
  rw [B_split,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx.2]) (sub_nonneg.mpr hx.2.le)

theorem left (hz : z ∈ levels) (hx : x ≤ z) : Plan.K z x = 2/(1+z) := by
  have hz' := sub_pos.mpr hz.2
  have h₁ : 0 < 1+z := by linarith only [hz.1]
  rw [Plan.K,min_eq_left (sub_le_sub_left hx _),B_split]
  field_simp

theorem right (hz : z ≤ x) : Plan.K z x = 2/B z*(1-x) := by
  rw [Plan.K,min_eq_right (sub_le_sub_left hz _)]
  ring

theorem kernel_ge (hz : z ∈ levels) (hx : x ∈ levels) : 1-x ≤ Plan.K z x := by
  rcases le_total x z with h | h
  · rw [left hz h,le_div_iff₀ (show 0 < 1+z by linarith only [hz.1])]
    nlinarith only [hz.1,hz.2,hx.1]
  rw [right h]
  exact le_mul_of_one_le_left (sub_nonneg.mpr hx.2.le)
    ((one_le_div (B_pos (levels_open hz))).mpr ((B_le_one _).trans (by norm_num)))

theorem kernel_le (hz : z ∈ levels) (x : ℝ) :
    Plan.K z x ≤ 2/B z*(1-x) := by
  rw [Plan.K,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by norm_num)) (B_pos (levels_open hz)).le

theorem decreasing (hz : z ∈ levels) : Antitone (Plan.K z) := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl (sub_le_sub_left h _)) (by norm_num))
    (B_pos (levels_open hz)).le

theorem ratio_left (hz : z ∈ levels) (hy : y ∈ levels) (hx : x ∈ levels)
    (h : z ≤ y) : Plan.K z x ≤ (1+y)/(1+z) * Plan.K y x := by
  have ha : 0 < 1+z := by linarith only [hz.1]
  have hb : 0 < 1+y := by linarith only [hy.1]
  rcases le_total x y with he | he
  · rw [left hy he]
    refine ((decreasing hz) hx.1).trans_eq ?_
    rw [left hz hz.1]
    field_simp
  have hu := sub_pos.mpr hy.2
  have hv := sub_pos.mpr hz.2
  rw [right (h.trans he),right he,B_split,B_split]
  field_simp
  nlinarith only [h,hx.2,mul_le_mul_of_nonneg_right (sub_le_sub_left h 1)
    (sub_nonneg.mpr hx.2.le)]

theorem ratio_right (hz : z ∈ levels) (hy : y ∈ levels) (h : z ≤ y) (x : ℝ) :
    Plan.K y x ≤ B z/B y * Plan.K z x := by
  have hz' := B_pos (levels_open hz)
  have hy' := B_pos (levels_open hy)
  have he := min_le_min (sub_le_sub_left h 1) (show 1-x ≤ 1-x from le_rfl)
  unfold Plan.K
  rw [show B z/B y * (2*min (1-z) (1-x)/B z) =
      2*min (1-z) (1-x)/B y by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hy'.le

theorem cont (z : ℝ) : Continuous (Plan.K z) := by
  unfold Plan.K
  exact (continuous_const.mul (continuous_const.min
    (continuous_const.sub continuous_id'))).div_const _

theorem integrable (z : ℝ) : IntegrableOn (Plan.K z) levels :=
  (cont z).integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem total (hz : z ∈ levels) : (∫ x in levels, Plan.K z x) = 1 := by
  have hI : IntegrableOn (Plan.K z) (Ico 0 z) :=
    (cont z).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hJ : IntegrableOn (Plan.K z) (Ico z 1) :=
    (cont z).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have ha : EqOn (Plan.K z) (fun _ => 2/(1+z)) (Ico 0 z) := fun _ hx => left hz hx.2.le
  have hb : EqOn (Plan.K z) (fun x => 2/B z*(1-x)) (Ico z 1) := fun _ hx => right hx.1
  rw [levels,← Ico_union_Ico_eq_Ico hz.1 hz.2.le,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico hI hJ,
    setIntegral_congr_fun measurableSet_Ico ha,setIntegral_congr_fun measurableSet_Ico hb,
    setIntegral_const,volume_real_Ico,sub_zero,max_eq_left hz.1,smul_eq_mul,integral_const_mul,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.2.le,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_id,smul_eq_mul]
  have hu := sub_pos.mpr hz.2
  have hv : 0 < 1+z := by linarith only [hz.1]
  rw [B_split]
  field_simp
  <;> ring

end Green
end PeriodicFronts
