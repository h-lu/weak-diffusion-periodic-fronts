module
public import Solutions.CompatibleLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strongly continuous translations on the joint space
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

def tailTranslate (y : ℝ) (f : TailSpace) : TailSpace :=
  ⟨⟨fun x => f (x-y), (map_continuous f).comp (continuous_id'.sub continuous_const)⟩, by
    have h : Tendsto (fun x : ℝ => x-y) (cocompact ℝ) (cocompact ℝ) := by
      have hc : Continuous (fun x : ℝ => x + y) := continuous_id'.add continuous_const
      refine Tendsto.of_tendsto_comp ?_ (Filter.comap_cocompact_le hc)
      simp only [Function.comp_def, sub_add_cancel]
      exact tendsto_id
    exact (zero_at_infty f).comp h⟩

theorem tailTranslate_cont (f : TailSpace) : Continuous (fun y => tailTranslate y f) := by
  have hu := ZeroAtInftyContinuousMap.uniformContinuous f
  refine Metric.continuous_iff.mpr fun y δ hδ => ?_
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuous_iff.mp hu (δ/2) (half_pos hδ)
  refine ⟨r,hr,fun t ht => lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  rw [dist_eq_norm]
  apply tail_bound
  intro x
  change |f (x-t) - f (x-y)| ≤ _
  rw [← Real.dist_eq]
  exact (hh (a := x-t) (b := x-y) (by
    rw [Real.dist_eq,show x-t-(x-y) = -(t-y) by ring,abs_neg]
    exact ht)).le

def translateLift (y : ℝ) (z : LiftSpace) : LiftSpace :=
  pack (shiftLp z.1.fst y) z.1.snd (tailTranslate y z.2)

theorem translateLift_norm (y : ℝ) (z : LiftSpace) : ‖translateLift y z‖ ≤ ‖z‖ := by
  have h : ‖tailTranslate y z.2‖ ≤ ‖z.2‖ := tail_bound fun x => tail_point z.2 (x-y)
  change max ‖WithLp.toLp 1 (shiftLp z.1.fst y,z.1.snd)‖ ‖tailTranslate y z.2‖ ≤
    max ‖z.1‖ ‖z.2‖
  apply max_le_max _ h
  rw [ambient_norm,ambient_norm]
  change ‖shiftLp z.1.fst y‖ + |z.1.snd| ≤ _
  rw [shiftLp_norm]

def slide (y : ℝ) : LiftSpace →L[ℝ] LiftSpace :=
  LinearMap.mkContinuous
    { toFun := translateLift y
      map_add' := by
        intro z w
        let L : L1 →ₗ[ℝ] L1 := Lp.compMeasurePreservingₗ ℝ _ (measurePreserving_sub_right volume y)
        apply Prod.ext
        · exact WithLp.ofLp_injective 1 (Prod.ext (map_add L z.1.fst w.1.fst) rfl)
        · ext x; rfl
      map_smul' := by
        intro c z
        let L : L1 →ₗ[ℝ] L1 := Lp.compMeasurePreservingₗ ℝ _ (measurePreserving_sub_right volume y)
        apply Prod.ext
        · exact WithLp.ofLp_injective 1 (Prod.ext (map_smul L c z.1.fst) rfl)
        · ext x; rfl }
    1 fun z => by rw [one_mul]; exact translateLift_norm y z

theorem slide_norm (y : ℝ) (z : LiftSpace) : ‖slide y z‖ ≤ ‖z‖ := translateLift_norm y z

theorem slide_cont (z : LiftSpace) : Continuous (fun y => slide y z) := by
  exact ((WithLp.prod_continuous_toLp 1 L1 ℝ).comp
    ((continuous_shiftLp (by simp) z.1.fst).prodMk (continuous_const (y := z.1.snd)))).prodMk
    (tailTranslate_cont z.2)

@[simp] theorem slide_zero (z : LiftSpace) : slide 0 z = z := by
  apply Prod.ext
  · exact WithLp.ofLp_injective 1 (Prod.ext (shiftLp_zero z.1.fst) rfl)
  · ext x
    change z.2 (x-0) = _
    rw [sub_zero]

theorem slide_matched (y : ℝ) {z : LiftSpace} (hz : z ∈ matched) :
    slide y z ∈ matched := by
  refine mem_matched.mpr ((shiftLp_ae z.1.fst y).trans ?_)
  exact (mem_matched.mp hz).comp_tendsto
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.tendsto_ae

end FieldCone
end PeriodicFronts
