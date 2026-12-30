module
public import Solutions.PressureWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive integral operators on the half-open interval of levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace LevelTransition

local notation "levelVolume" => volume.restrict (Ico (0 : ℝ) 1)

def transport (Q : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  ∫ y in levels, v y * Q y x

/-- Row mass may be less than one, including zero. Nonnegativity, bounds
and pointwise conclusions are only required on the half-open level interval. -/
structure Rows (Q : ℝ → ℝ → ℝ) (a C : ℝ) : Prop where
  bound : 0 ≤ C
  joint : Integrable (Function.uncurry Q) ((levelVolume).prod levelVolume)
  col : ∀ x ∈ levels, IntegrableOn (fun y => Q y x) levels
  nonneg : ∀ y ∈ levels, ∀ x ∈ levels, 0 ≤ Q y x
  upper : ∀ y ∈ levels, ∀ x ∈ levels, Q y x ≤ C*(1-x)
  mass : ∀ y ∈ levels, (∫ x in levels, Q y x) = a

def Density (v : ℝ → ℝ) (m : ℝ) : Prop :=
  IntegrableOn v levels ∧ (∀ x ∈ levels, 0 ≤ v x) ∧ (∫ x in levels, v x) = m

variable {Q : ℝ → ℝ → ℝ} {a C m r : ℝ} {v : ℝ → ℝ}

theorem ae_level : ∀ᵐ x ∂levelVolume, x ∈ levels := ae_restrict_mem measurableSet_Ico

theorem ae_pair : ∀ᵐ p ∂((levelVolume).prod levelVolume), p.1 ∈ levels ∧ p.2 ∈ levels := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

theorem Rows.norm_le (h : Rows Q a C) (hy : y ∈ levels) (hx : x ∈ levels) :
    ‖Q y x‖ ≤ C := by
  rw [Real.norm_of_nonneg (h.nonneg y hy x hx)]
  exact (h.upper y hy x hx).trans
    (mul_le_of_le_one_right h.bound (sub_le_self _ hx.1))

theorem Rows.product (h : Rows Q a C) (hv : IntegrableOn v levels) :
    Integrable (Function.uncurry (fun y x => v y * Q y x)) ((levelVolume).prod levelVolume) := by
  have hi : Integrable v levelVolume := hv
  exact (hi.comp_fst levelVolume).mul_bdd h.joint.aestronglyMeasurable
    (ae_pair.mono fun _ hp => h.norm_le hp.1 hp.2)

theorem Rows.at_level (h : Rows Q a C) (hv : IntegrableOn v levels) (hx : x ∈ levels) :
    IntegrableOn (fun y => v y * Q y x) levels :=
  Integrable.mul_bdd hv (h.col x hx).aestronglyMeasurable
    (ae_level.mono fun _ hy => h.norm_le hy hx)

theorem Rows.integral (h : Rows Q a C) (hv : IntegrableOn v levels) :
    (∫ x in levels, transport Q v x) = (∫ y in levels, v y) * a := by
  unfold transport
  refine (integral_integral_swap (h.product hv)).symm.trans ?_
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ico ?_
  intro y hy
  change (∫ x in levels, v y * Q y x) = v y * a
  rw [integral_const_mul,h.mass y hy]

theorem Rows.push (h : Rows Q a C) (hv : Density v m) : Density (transport Q v) (m*a) := by
  refine ⟨(h.product hv.1).integral_prod_right,?_,(h.integral hv.1).trans ?_⟩
  · intro x hx
    exact setIntegral_nonneg measurableSet_Ico
      (fun y hy => mul_nonneg (hv.2.1 y hy) (h.nonneg y hy x hx))
  rw [hv.2.2]

theorem Rows.majorant (h : Rows Q a C) (hv : Density v m) (hx : x ∈ levels) :
    transport Q v x ≤ m*(C*(1-x)) := by
  rw [← hv.2.2,← integral_mul_const]
  apply setIntegral_mono_on (h.at_level hv.1 hx) (hv.1.mul_const _) measurableSet_Ico
  exact fun y hy => mul_le_mul_of_nonneg_left (h.upper y hy x hx) (hv.2.1 y hy)

def common (r : ℝ) (x : ℝ) : ℝ := (2*r)*(1-x)

theorem common_density (hr : 0 ≤ r) : Density (common r) r := by
  have hi : IntegrableOn (fun x : ℝ => 1-x) levels :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self
  refine ⟨hi.const_mul _,fun x hx => mul_nonneg (by positivity) (sub_nonneg.mpr hx.2.le),?_⟩
  unfold common
  rw [integral_const_mul,weight_half]
  ring

def remainder (Q : ℝ → ℝ → ℝ) (r : ℝ) (y x : ℝ) : ℝ := Q y x - common r x

theorem Rows.subtract (h : Rows Q 1 C) (hr : 0 ≤ r)
    (hl : ∀ y ∈ levels, ∀ x ∈ levels, common r x ≤ Q y x) :
    Rows (remainder Q r) (1-r) C := by
  have hb := common_density hr
  have hi : Integrable (common r) levelVolume := hb.1
  refine ⟨h.bound,h.joint.sub (hi.comp_snd levelVolume),
    fun x hx => (h.col x hx).sub (integrable_const (μ := levelVolume) (common r x)),
    fun y hy x hx => sub_nonneg.mpr (hl y hy x hx),
    fun y hy x hx => (sub_le_self _ (hb.2.1 x hx)).trans (h.upper y hy x hx),?_⟩
  intro y hy
  have ha : IntegrableOn (Q y) levels := by
    by_contra hf
    exact one_ne_zero ((h.mass y hy).symm.trans (integral_undef hf))
  unfold remainder
  rw [integral_sub ha hb.1,h.mass y hy,hb.2.2]

end LevelTransition
end PeriodicFronts
