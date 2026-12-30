module
public import Solutions.ShortTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity and uniform smallness of the rescaled physical trajectory
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

open Plan
variable {d ε η t δ : ℝ} {q : D d} {w z : LiftSpace}
variable (hε : 0 < ε) (hη : 0 < η)

theorem joint_near (z : LiftSpace) (d : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), ∀ q : D d, Fits q p.1 →
      dist (joint hε hη q p.1 p.2) z < δ := by
  have hh : ∀ᶠ p in 𝓝 (z,(0:ℝ)), dist p.1 z < δ :=
    (continuous_fst.tendsto (z,(0:ℝ))).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [ambient_near hε hη z hδ,tail_near hε hη z d hδ,hh] with p ha hb hc
  intro q hq
  by_cases ht : 0 < p.2
  · rw [joint_pos hε hη q _ ht, Prod.dist_eq,max_lt_iff,lifted_val hε hη _ ht]
    refine ⟨?_,hb ht q hq⟩
    have hh := ha ht
    rw [hq.1] at hh
    exact hh
  rw [joint,if_neg ht]
  exact hc

theorem joint_cont_zero (hw : Fits q w) : ContinuousAt (joint hε hη q w) 0 := by
  rw [ContinuousAt,joint_zero]
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have h : Continuous (fun t : ℝ => (w,t)) := continuous_const.prodMk continuous_id'
  exact ((h.tendsto 0).eventually (joint_near hε hη w d hδ)).mono (fun _ hs => hs q hw)

theorem joint_cont_pos (q : D d) (w : LiftSpace) (ht : 0 < t) :
    ContinuousAt (joint hε hη q w) t := by
  have hx := ((continuous_jet d).tendsto _).comp (evolveX_contAt hε hη q ht).tendsto
  have hg := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul 2
  rw [mul_zero] at hg
  have hv (s : ℝ) (hs : 0 < s) :
      evolveN hε hη q s =ᵐ[volume] density (base (evolveX hε hη q s)) := by
    rw [evolveX_base hε hη _ hs]
    exact evolveN_ae hε hη q hs
  have hu : Tendsto (fun s => (joint hε hη q w s).2) (𝓝 t)
      (𝓝 (joint hε hη q w t).2) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [joint_pos hε hη _ _ hs,joint_pos hε hη _ _ ht,dist_eq_norm]
    apply tail_bound
    intro x
    change |(lifted hε hη q s).2 x - (lifted hε hη q t).2 x| ≤ _
    rw [lifted_rep hε hη q hs,lifted_rep hε hη q ht,sub_sub_sub_cancel_right]
    exact (point_gap ((evolveN_regular hε hη _).contDiff hs)
      ((evolveN_regular hε hη _).contDiff ht) (hv _ hs) (hv _ ht) x).1
  have ha : Tendsto (fun s => (joint hε hη q w s).1) (𝓝 t)
      (𝓝 (joint hε hη q w t).1) := by
    rw [joint_pos hε hη _ _ ht,lifted_val hε hη _ ht]
    refine ((ambientFlow_cont hε hη q.val).continuousAt (Ici_mem_nhds ht)).tendsto.congr' ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [joint_pos hε hη _ _ hs,lifted_val hε hη _ hs]
    rfl
  exact ha.prodMk_nhds hu

theorem joint_cont (hw : Fits q w) : ContinuousOn (joint hε hη q w) (Ici 0) := by
  intro s hs
  rcases (mem_Ici.mp hs).eq_or_lt with hs|hs
  · rw [← hs]
    exact (joint_cont_zero hε hη hw).continuousWithinAt
  exact (joint_cont_pos hε hη q w hs).continuousWithinAt

def path (hw : Fits q w) {T : ℝ} (hT : 0 < T) : History :=
  ⟨fun t => joint hε hη q w (T*t),
    (joint_cont hε hη hw).comp_continuous (continuous_const.mul continuous_subtype_val)
      (fun t => mul_nonneg hT.le t.property.1)⟩

theorem path_fits (hw : Fits q w) {T : ℝ} (hT : 0 < T) (t : Tick) :
    Fits (evolveD hε hη q (T*t)) (path hε hη hw hT t) :=
  joint_fits hε hη hw (mul_nonneg hT.le t.property.1)

def deltaPath (z : LiftSpace) (hw : Fits q w) {T : ℝ} (hT : 0 < T) : History :=
  path hε hη hw hT - ContinuousMap.const Tick z

theorem small_history (z : LiftSpace) (d : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), ∀ (hT : 0 < p.2) (q : D d) (hw : Fits q p.1),
      ‖deltaPath hε hη z hw hT‖ < δ := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (joint_near hε hη z d hδ)
  filter_upwards [Metric.ball_mem_nhds (z,(0:ℝ)) hr] with p hp
  intro hT q hw
  apply (ContinuousMap.norm_lt_iff _ hδ).mpr
  intro t
  change ‖joint hε hη q p.1 (p.2*t) - z‖ < δ
  rw [← dist_eq_norm]
  refine h (y := (p.1,p.2*t)) ?_ q hw
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hT] at hp
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg
    (mul_nonneg hT.le t.property.1)]
  exact ⟨hp.1,(mul_le_of_le_one_right hT.le t.property.2).trans_lt hp.2⟩

end FieldCone
end PeriodicFronts
