module
public import Solutions.LiftTranslation
public import Solutions.HeatAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dilation of the translation parameter without differentiating a translated datum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

def mixed (s : ℝ) (k : L1) (z : LiftSpace) : LiftSpace :=
  ∫ y, k y • slide (√s*y) z

theorem mixed_int (s : ℝ) (k : L1) (z : LiftSpace) :
    Integrable (fun y => k y • slide (√s*y) z) :=
  (l1_integrable k).smul_bdd ‖z‖
    ((slide_cont z).comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun y => slide_norm _ z)

theorem mixed_norm (s : ℝ) (k : L1) (z : LiftSpace) :
    ‖mixed s k z‖ ≤ ‖k‖ * ‖z‖ := by
  rw [mixed,l1_norm,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (mixed_int s k z).norm ((l1_integrable k).abs.mul_const _) fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (slide_norm _ _) (abs_nonneg _)

theorem mixed_add (s : ℝ) (k : L1) (z w : LiftSpace) :
    mixed s k (z+w) = mixed s k z + mixed s k w := by
  unfold mixed
  rw [← integral_add (mixed_int s k z) (mixed_int s k w)]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_add]
  exact smul_add (k y) (slide (√s*y) z) (slide (√s*y) w)

theorem mixed_smul (s : ℝ) (k : L1) (c : ℝ) (z : LiftSpace) :
    mixed s k (c • z) = c • mixed s k z := by
  unfold mixed
  refine Eq.trans ?_ (integral_smul c (fun y => k y • slide (√s*y) z))
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul, smul_comm (k y) c]

def blend (s : ℝ) : L1 →L[ℝ] LiftSpace →L[ℝ] LiftSpace :=
  LinearMap.mkContinuous₂
    { toFun := fun k =>
        { toFun := mixed s k
          map_add' := mixed_add s k
          map_smul' := mixed_smul s k }
      map_add' := by
        intro k l
        apply LinearMap.ext
        intro z
        change mixed s (k+l) z = mixed s k z + mixed s l z
        unfold mixed
        rw [← integral_add (mixed_int _ _ _) (mixed_int _ _ _)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add k l] with x hx
        rw [hx,Pi.add_apply]
        exact add_smul (k x) (l x) (slide (√s*x) z)
      map_smul' := by
        intro c k
        apply LinearMap.ext
        intro z
        change mixed s (c • k) z = c • mixed s k z
        unfold mixed
        refine Eq.trans ?_ (integral_smul c (fun y => k y • slide (√s*y) z))
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c k] with x hx
        rw [hx,Pi.smul_apply,smul_assoc] }
    1 (fun k z => by rw [one_mul]; exact mixed_norm s k z)

theorem blend_eq (s : ℝ) (k : L1) (z : LiftSpace) :
    blend s k z = ∫ y, k y • slide (√s*y) z := rfl

theorem blend_norm (s : ℝ) (k : L1) (z : LiftSpace) :
    ‖blend s k z‖ ≤ ‖k‖ * ‖z‖ := mixed_norm s k z

theorem blend_matched (s : ℝ) (k : L1) {z : LiftSpace} (hz : z ∈ matched) :
    blend s k z ∈ matched :=
  integral_matched (mixed_int s k z) (Eventually.of_forall fun y =>
    matched.smul_mem (k y) (slide_matched _ hz))

theorem blend_fixed (k : L1) (z : LiftSpace) :
    Continuous (fun s => blend s k z) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s y => k y • slide (√s*y) z) (f := fun y => k y • slide (√s*y) z)
    (fun y => |k y| * ‖z‖)
    (Eventually.of_forall fun r => (mixed_int r k z).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun y => ?_)
    ((l1_integrable k).abs.mul_const _) (Eventually.of_forall fun y => ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (slide_norm _ _) (abs_nonneg _)
  · exact (continuous_const (y := k y) |>.smul
      ((slide_cont z).comp (Real.continuous_sqrt.mul (continuous_const (y := y))))).tendsto s

theorem blend_cont {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → LiftSpace}
    (k : L1) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => blend (f a) k (g a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine tendsto_of_tendsto_of_dist (((blend_fixed k (g a)).comp hf).tendsto a) ?_
  have hh := ((hg.tendsto a).dist (tendsto_const_nhds (x := g a))).const_mul ‖k‖
  rw [dist_self,mul_zero] at hh
  refine squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) hh
  simp only [Function.comp_apply,dist_eq_norm]
  rw [norm_sub_rev,← map_sub]
  exact blend_norm _ _ _

theorem blend_spatial (s : ℝ) (k : L1) (z : LiftSpace) :
    spatial (blend s k z) = ∫ y, k y • shiftLp (spatial z) (√s*y) := by
  rw [blend_eq,← spatial.integral_comp_comm (mixed_int _ _ _)]
  simp_rw [map_smul]
  rfl

theorem blend_scalar (s : ℝ) (k : L1) (z : LiftSpace) :
    scalar (blend s k z) = (∫ y, k y) * scalar z := by
  rw [blend_eq,← scalar.integral_comp_comm (mixed_int _ _ _), ← integral_mul_const]
  simp_rw [map_smul]
  rfl

end FieldCone
end PeriodicFronts
