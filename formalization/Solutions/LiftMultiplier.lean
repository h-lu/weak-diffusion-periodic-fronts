module
public import Solutions.ScaleHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Multiplication by the reference slope and by a continuous tail
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open scoped ENNReal
abbrev SupClass := SpaceLp ∞

theorem tail_mem (f : TailSpace) : MemLp f ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (map_continuous f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.toBCF.norm_coe_le_norm)

def tailClass : TailSpace →L[ℝ] SupClass :=
  LinearMap.mkContinuous
    { toFun := fun f => (tail_mem f).toLp _
      map_add' := fun f g => MemLp.toLp_add (tail_mem f) (tail_mem g)
      map_smul' := fun c f => MemLp.toLp_const_smul c (tail_mem f) }
    1 fun f => by
      change ‖(tail_mem f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul,Lp.norm_toLp,eLpNorm_exponent_top (map_continuous f).aestronglyMeasurable]
      have h := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure ℝ))
        (f := (f : ℝ → ℝ)) (C := ‖f‖) (Eventually.of_forall f.toBCF.norm_coe_le_norm)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _))

theorem tailClass_ae (f : TailSpace) : (tailClass f : ℝ → ℝ) =ᵐ[volume] f :=
  (tail_mem f).coeFn_toLp

def timesL : SupClass →L[ℝ] L1 →L[ℝ] L1 := by
  let : ENNReal.HolderTriple ∞ 1 1 := ENNReal.HolderConjugate.top_one
  exact (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 1 1

theorem timesL_ae (m : SupClass) (a : L1) :
    (timesL m a : ℝ → ℝ) =ᵐ[volume] fun x => m x * a x := by
  let : ENNReal.HolderTriple ∞ 1 1 := ENNReal.HolderConjugate.top_one
  exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) m a

def slopeFactor (x : ℝ) := 1-2*ref x

theorem slopeFactor_bdd (x : ℝ) : |slopeFactor x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := ref_bounds x
  unfold slopeFactor
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem slopeFactor_cont : Continuous slopeFactor :=
  continuous_const.sub (continuous_const.mul ref_cont)

theorem slopeFactor_mem : MemLp slopeFactor ∞ volume :=
  memLp_top_of_bound slopeFactor_cont.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (slopeFactor_bdd x))

def slopeClass : SupClass := slopeFactor_mem.toLp _

theorem slopeClass_ae : (slopeClass : ℝ → ℝ) =ᵐ[volume] slopeFactor :=
  slopeFactor_mem.coeFn_toLp

def slopeTail (f : TailSpace) : TailSpace :=
  ⟨⟨fun x => slopeFactor x*f x,slopeFactor_cont.mul (map_continuous f)⟩,by
    have hh := (zero_at_infty f)
    rw [tendsto_zero_iff_norm_tendsto_zero] at hh ⊢
    refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hh
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (slopeFactor_bdd x)⟩

def slopeAction : TailSpace →L[ℝ] TailSpace :=
  LinearMap.mkContinuous
    { toFun := slopeTail
      map_add' := by
        intro f g
        ext x
        exact mul_add (slopeFactor x) (f x) (g x)
      map_smul' := by
        intro r f
        ext x
        exact mul_left_comm (slopeFactor x) r (f x) }
    1 fun f => by
      rw [one_mul]
      apply tail_bound
      intro x
      change |slopeFactor x * f x| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (slopeFactor_bdd x)).trans (tail_point f x)

def refCurvature : TailSpace :=
  ⟨⟨refDD,refDD_cont⟩,by
    change Tendsto (fun x => refDD x) (cocompact ℝ) (𝓝 0)
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    constructor
    · have h := ref_ends.1
      simpa only [refDD,refD,mul_zero,zero_mul] using
        (((h.const_mul 2).mul (h.const_sub 1)).const_mul 2).mul ((h.const_mul 2).const_sub 1)
    · have h := ref_ends.2
      simpa only [refDD,refD,sub_self,mul_zero,zero_mul] using
        (((h.const_mul 2).mul (h.const_sub 1)).const_mul 2).mul ((h.const_mul 2).const_sub 1)⟩

def refMobility : TailSpace :=
  ⟨⟨fun x => ref x * (1-ref x), ref_cont.mul (continuous_const.sub ref_cont)⟩,by
    change Tendsto (fun x => ref x*(1-ref x)) (cocompact ℝ) (𝓝 0)
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    constructor
    · simpa only [zero_mul] using ref_ends.1.mul (ref_ends.1.const_sub 1)
    · simpa only [sub_self,mul_zero] using ref_ends.2.mul (ref_ends.2.const_sub 1)⟩

theorem refMobility_int : Integrable (refMobility : ℝ → ℝ) := by
  refine (refD_int.div_const 2).congr (Eventually.of_forall fun x => ?_)
  change refD x / 2 = ref x * (1-ref x)
  unfold refD
  ring

end FieldCone
end PeriodicFronts
