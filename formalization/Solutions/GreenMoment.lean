module
public import Solutions.GreenKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local integrability and exact secants for the level Green potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

/-- Data from one past slice. No pointwise differentiability or continuity
is required of g. -/
structure Source (g : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  moment : IntegrableOn (fun x => (1-x)*g x) levels
  point : ∀ x ∈ levels, |g x| ≤ C * B x ^ (-(5:ℝ)/4)

def prior (g : ℝ → ℝ) (y : ℝ) := ∫ x in Ico 0 y, g x

def after (g : ℝ → ℝ) (y : ℝ) := ∫ x in Ico y 1, (1-x)*g x

def value (g : ℝ → ℝ) (y : ℝ) := 2*((1-y)*prior g y + after g y)

def major (C : ℝ) (x : ℝ) := C*(1-x)^(-(5:ℝ)/4)

theorem major_cont (C : ℝ) (hx : x ∈ levels) : ContinuousAt (major C) x :=
  continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
    (Or.inl (sub_pos.mpr hx.2).ne'))

theorem major_mono (hC : 0 < C) : MonotoneOn (major C) levels := by
  intro s _ t ht he
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos
    (sub_pos.mpr ht.2) (sub_le_sub_left he _) (by norm_num)) hC.le

namespace Source
variable (hg : Source g C)
include hg

theorem bound (hx : x ∈ levels) : |g x| ≤ major C x :=
  (hg.point x hx).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2) (B_lower hx) (by norm_num)) hg.pos.le)

theorem integrable_before (hb : b ∈ levels) : IntegrableOn g (Ico 0 b) := by
  have hi := hg.moment.mono_set (Ico_subset_Ico_right hb.2.le)
  have h₁ : IntegrableOn (fun t => (1-t)⁻¹) (Ico (0:ℝ) b) := by
    have hc : ContinuousOn (fun t => (1-t)⁻¹) (Icc (0:ℝ) b) :=
      (continuousOn_const.sub continuousOn_id).inv₀
        (fun _ ht => (sub_pos.mpr (ht.2.trans_lt hb.2)).ne')
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have h₂ : ∀ᵐ t ∂volume.restrict (Ico 0 b), ‖(1-t)⁻¹‖ ≤ (1-b)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hb.2).le))]
    exact inv_anti₀ (sub_pos.mpr hb.2) (sub_le_sub_left ht.2.le 1)
  have h₃ : IntegrableOn (fun t => (1-t)*g t*(1-t)⁻¹) (Ico 0 b) :=
    Integrable.mul_bdd hi h₁.aestronglyMeasurable h₂
  refine h₃.congr_fun (fun t ht => ?_) measurableSet_Ico
  have hp := (sub_pos.mpr (ht.2.trans hb.2)).ne'
  field_simp

theorem integrable_segment (ha : a ∈ levels) (hb : b ∈ levels) :
    IntegrableOn g (Ico a b) :=
  (hg.integrable_before hb).mono_set (Ico_subset_Ico_left ha.1)

theorem integrable_after (ha : a ∈ levels) :
    IntegrableOn (fun x => (1-x)*g x) (Ico a 1) :=
  hg.moment.mono_set (Ico_subset_Ico_left ha.1)

theorem prior_add (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    prior g b = prior g a + ∫ x in Ico a b, g x := by
  rw [prior,← Ico_union_Ico_eq_Ico ha.1 hab,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      (hg.integrable_before ha) (hg.integrable_segment ha hb)]
  rfl

theorem after_add (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    after g a = (∫ x in Ico a b, (1-x)*g x) + after g b := by
  rw [after,← Ico_union_Ico_eq_Ico hab hb.2.le,
    setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
      ((hg.integrable_after ha).mono_set (Ico_subset_Ico_right hb.2.le))
      (hg.integrable_after hb)]
  rfl

end Source

theorem weighted_rep (hy : y ∈ levels) (hbefore : IntegrableOn g (Ico 0 y))
    (hafter : IntegrableOn (fun x => (1-x)*g x) (Ico y 1)) :
    (∫ x in levels, Plan.K y x * g x) = value g y / B y := by
  have ha : EqOn (fun x => Plan.K y x*g x) (fun x => 2/(1+y)*g x) (Ico 0 y) :=
    fun _ hx => by dsimp only; rw [left hy hx.2.le]
  have hb : EqOn (fun x => Plan.K y x*g x) (fun x => 2/B y*((1-x)*g x)) (Ico y 1) :=
    fun _ hx => by dsimp only; rw [right hx.1,mul_assoc]
  have hi := IntegrableOn.congr_fun (hbefore.const_mul (2/(1+y))) ha.symm measurableSet_Ico
  have hj := IntegrableOn.congr_fun (hafter.const_mul (2/B y)) hb.symm measurableSet_Ico
  rw [levels,← Ico_union_Ico_eq_Ico hy.1 hy.2.le,setIntegral_union
    Ico_disjoint_Ico_same measurableSet_Ico hi hj,setIntegral_congr_fun measurableSet_Ico ha,
    setIntegral_congr_fun measurableSet_Ico hb,integral_const_mul,integral_const_mul]
  change 2/(1+y)*prior g y + 2/B y*after g y = _
  have hu := sub_pos.mpr hy.2
  have hv : 0 < 1+y := by linarith only [hy.1]
  rw [value,B_split]
  field_simp
  <;> ring

theorem Source.representation (hg : Source g C) (hy : y ∈ levels) :
    (∫ x in levels, Plan.K y x * g x) = value g y / B y :=
  weighted_rep hy (hg.integrable_before hy) (hg.integrable_after hy)

end Green
end PeriodicFronts
