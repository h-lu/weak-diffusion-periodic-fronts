module
public import Solutions.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Identifying the complete and sectional inverse coordinates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem FullProfile.front (h : FullProfile ε Y n) (t : ℝ) : Front (base (Y t)) := by
  have hd := (h.space t).differentiable (by simp)
  have hc : ContDiff ℝ 1 (deriv (n t)) :=
    (h.classical.2.2.2.2 _ (mem_univ t)).2.1.deriv'
  have ha : AntitoneOn (deriv (n t)) (Ici d) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuous.continuousOn
      (hc.differentiable one_ne_zero).differentiableOn
    rw [interior_Ici]
    intro z hz
    simpa only [add_sub_cancel] using h.concave t (z-d) (sub_pos.mpr hz)
  suffices hh : FrontShapeAt d (n t) from hh.front (h.version t)
  refine ⟨hd,hc.continuous,h.pos t,h.interior t,h.symm t,?_⟩
  intro x y hxy
  have hh := ha (le_add_of_nonneg_right (abs_nonneg x))
    (le_add_of_nonneg_right ((abs_nonneg _).trans hxy)) (add_le_add_right hxy d)
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at hh
  rwa [abs_of_nonpos hx,← sub_eq_add_neg,slope_symmetric hd (h.symm t)] at hh

theorem Invariant.front (h : Invariant ε η K) (hp : p ∈ K) : Front (base p) := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  exact hn.front _

theorem stateN_front (p : X d) : stateN p = frontN (base p) := by
  classical
  unfold stateN frontN
  rfl

theorem stateQ_front (p : X d) : stateQ p = frontQ (base p) := by
  unfold stateQ stateLevel
  rw [stateN_front]
  rfl

theorem stateV_front (p : X d) : stateV p = frontV (base p) := by
  unfold stateV
  rw [stateN_front,stateQ_front]
  rfl

theorem Front.state_cost (hp : Front (base p)) (y : ℝ) :
    levelCost p y = frontCost (base p) y := by
  have he : anchored (density (base p)) = anchored (frontN (base p)) :=
    funext fun _ => intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hp.version.symm)
  rw [levelCost,stateQ_front,cumulative,he,frontCost,frontTail]
  ring

theorem Front.radius_eq (hp : Front (base p)) : stateR p = frontR (base p) := by
  have he := hp.state_cost 0
  rw [levelCost,stateQ_front,hp.Q_zero,sub_zero,mul_zero,add_zero,hp.cost_zero] at he
  exact he

theorem Invariant.edge_cont (h : Invariant ε η K) :
    ContinuousOn (fun z : X d × ℝ => edgeCost (base z.1) z.2) (K ×ˢ Icc 0 1) := by
  rintro ⟨p,y⟩ hp
  have hc := (h.front hp.1).edge_cont y hp.2
  have hv := hc.comp (x := (p,y)) (s := K ×ˢ Icc (0:ℝ) 1) continuousAt_snd.continuousWithinAt
    (fun _ hz => hz.2)
  have ht := ((tendsto_iff_dist_tendsto_zero.mp (((continuous_base d).comp continuous_fst).tendsto
    (p,y))).const_mul 8).mono_left (nhdsWithin_le_nhds (s := K ×ˢ Icc (0:ℝ) 1))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_dist hv (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [dist_comm]
  exact (h.front hz.1).edge_dist (h.front hp.1) hz.2

theorem Front.Q_lower {q : D d} (hp : Front q) (hy : y ∈ levels) :
    frontV q 0 * y ≤ frontQ q y := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,hp.Q_zero,mul_zero]
  have hi : Icc 0 y ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  have hr := rate_lower (H := frontV q 0) h
    (f := frontQ q) (fun _ hx => (hp.Q_cont (levels_open (hi hx))).continuousWithinAt)
    (fun x hx => ⟨_,hp.Q_deriv (levels_open (hi (Ioo_subset_Icc_self hx))),
      hp.V_inc zero_level (hi (Ioo_subset_Icc_self hx)) hx.1.le⟩)
  simpa only [hp.Q_zero,sub_zero] using hr

theorem Front.cost_quadratic {q : D d} (hp : Front q) (hy : y ∈ levels) :
    frontCost q y + frontV q 0 * y^2 ≤ frontR q := by
  rcases hy.1.eq_or_lt with h|h
  · simp [← h,hp.cost_zero]
  let f (z : ℝ) := frontCost q z + frontV q 0 * z^2
  have hi : Icc 0 y ⊆ levels := fun _ hx => ⟨hx.1,hx.2.trans_lt hy.2⟩
  have hf (z : ℝ) (hz : z ∈ levels) : HasDerivAt f
      (-2*frontQ q z+frontV q 0*(2*z)) z :=
    ((hp.cost_deriv (levels_open hz)).fun_add
      (((hasDerivAt_id' z).fun_pow 2).const_mul (frontV q 0))).congr_deriv (by ring)
  have hh := rate_upper h (H := 0) (f := f)
    (fun _ hx => (hf _ (hi hx)).continuousAt.continuousWithinAt)
    (fun z hz => ⟨_,hf z (hi (Ioo_subset_Icc_self hz)),by
      linarith only [hp.Q_lower (hi (Ioo_subset_Icc_self hz))]⟩)
  simpa [f,hp.cost_zero] using hh

end PeriodicFronts

