module
public import Solutions.RestartGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Strong continuity of the solution operator for positive times
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d ε η t : ℝ} {α : Type*} {l : Filter α} {Q : α → D d} {S : α → ℝ} {q : D d}

theorem evolveD_tendsto (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t)
    (hq : Tendsto Q l (𝓝 q)) (hs : Tendsto S l (𝓝 t)) :
    Tendsto (fun i => evolveD hε hη (Q i) (S i)) l (𝓝 (evolveD hε hη q t)) := by
  obtain ⟨C,_,hc⟩ := segment_uniform_lip hε hη (show 0 ≤ t+1 by positivity)
    (show 0 ≤ ‖q.val‖+1 by positivity)
  have h₀ := (continuous_subtype_val.tendsto q |>.comp hq).norm.eventually_lt_const
    (lt_add_one ‖q.val‖)
  have h₁ := ((evolveD_mild hε hη q).2.1.continuousAt (Ici_mem_nhds ht)).tendsto.comp hs
  have h₂ := (((tendsto_iff_dist_tendsto_zero.mp hq).const_mul C).add
    (tendsto_iff_dist_tendsto_zero.mp h₁))
  rw [mul_zero,add_zero] at h₂
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂
  filter_upwards [h₀,hs.eventually (Icc_mem_nhds ht (lt_add_one t))] with i hi hi'
  refine (dist_triangle _ (evolveD hε hη q (S i)) _).trans (add_le_add ?_ le_rfl)
  exact hc (Q i).val q.val _ _ (ambientFlow_segment hε hη _ (by positivity))
    (ambientFlow_segment hε hη _ (by positivity)) hi.le (lt_add_one _).le _ hi'

theorem nonlinearCost_cont (ε M : ℝ) : Continuous (nonlinearCost ε M) := by
  unfold nonlinearCost
  fun_prop

theorem evolveX_tendsto (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t)
    (hq : Tendsto Q l (𝓝 q)) (hs : Tendsto S l (𝓝 t)) :
    Tendsto (fun i => evolveX hε hη (Q i) (S i)) l (𝓝 (evolveX hε hη q t)) := by
  obtain ⟨M,K,_,_,hb⟩ := stripBounds_ball (d := d) hε hη (half_pos ht)
    (show 0 < t+1 by positivity) (show 0 ≤ ‖q.val‖+1 by positivity)
  have h₀ := (continuous_subtype_val.tendsto q |>.comp hq).norm.eventually_lt_const
    (lt_add_one ‖q.val‖)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have he : Continuous (fun r => 2*(2*(nonlinearCost ε M r*K))) :=
    continuous_const.mul (continuous_const.mul ((nonlinearCost_cont ε M).mul continuous_const))
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), 2*(2*(nonlinearCost ε M r*K)) < δ :=
    (he.tendsto 0).eventually_lt_const (by simpa [nonlinearCost] using hδ)
  obtain ⟨r,hr,hδ'⟩ := (Eventually.and
    (Ioo_mem_nhdsGT (half_pos ht) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (t/2))
    (hd.filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (evolveD_tendsto hε hη ht hq hs)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (evolveD_tendsto hε hη
    (show 0 < t-r by linarith [hr.2]) hq (hs.sub_const r))
  have h₃ := (h₁.add h₁.sqrt).add ((((h₂.sqrt).const_mul (smoothCost ε r)).add_const
    (2*(nonlinearCost ε M r*K))).const_mul 2)
  simp only [sqrt_zero,mul_zero,zero_add] at h₃
  have ht' : t/2+r < t := by linarith [hr.2]
  filter_upwards [h₀,hs.eventually (Icc_mem_nhds ht' (lt_add_one t)),
    h₃.eventually_lt_const hδ'] with i hi hi' h
  exact (regular_restart_estimate hε hη (hb (Q i) hi.le) (hb q (lt_add_one _).le)
    (half_pos ht) hi' ⟨ht'.le,(lt_add_one _).le⟩ hr.1).trans_lt h

theorem evolveX_cont_data (hε : 0 < ε) (hη : 0 < η) (ht : 0 < t) :
    Continuous fun q : D d => evolveX hε hη q t :=
  continuous_iff_continuousAt.mpr fun _ => evolveX_tendsto hε hη ht tendsto_id tendsto_const_nhds

theorem evolveX_contAt (hε : 0 < ε) (hη : 0 < η) (q : D d) (ht : 0 < t) :
    ContinuousAt (evolveX hε hη q) t :=
  evolveX_tendsto hε hη ht tendsto_const_nhds tendsto_id

theorem evolveX_cont (hε : 0 < ε) (hη : 0 < η) (x : X d) :
    ContinuousOn (evolveX hε hη (base x)) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · rw [← h]
    exact evolveX_cont_zero hε hη x
  exact (evolveX_contAt hε hη (base x) h).continuousWithinAt

end PeriodicFronts
