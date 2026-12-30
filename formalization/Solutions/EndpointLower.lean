module
public import Solutions.EndpointTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The uniform lower bound on B times the inverse slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Reference.Controls
variable {R : Reference d} {z m : ℝ} (hc : R.Controls K) (h : Invariant ε η K)
include hc h

theorem test_eq (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ Icc (0:ℝ) 1) :
    edgeTest R.coefficient m (relativeLevel R.threshold p z) (stateP p) y =
    (R.test p z y-m)*(1-relativeLevel R.threshold p z*stateP p y) := by
  have hh := hc.denominator h hp hz hy
  unfold test edgeTest
  field_simp
  ring

theorem test_impossible (hp : CompleteIn ε η K Y) (hn : FullProfile ε Y n)
    (hz : z ∈ R.domain) (hy : y ∈ Ioo (0:ℝ) 1)
    (hmt : ∀ t, R.test (Y t) z y ≤ R.test (Y 0) z y)
    (hmz : IsMaxOn (fun u => R.test (Y 0) u y) R.domain z)
    (hmy : IsMaxOn (R.test (Y 0) z) (Icc 0 1) y) : False := by
  let p := Y 0
  let r := relativeLevel R.threshold p z
  let m := R.test p z y
  let D := B y+m
  have hp' : p ∈ K := (hp.2 0).1
  have hy' := Ioo_subset_Ico_self hy
  have hi := Ioo_subset_Icc_self hy
  have hf := R.coeff_pos hc.band.floor
  have hg := hc.slope_margin h hp' hz hy'
  have he : D = R.coefficient/(stateV p y-r) := by
    unfold D m r
    rw [hc.test_slope h hp' hz hy']
    ring
  have hv := R.gap_pos.trans_le hg
  have hd : 0 < D := he.symm ▸ div_pos hf hv
  have hud : D*R.gap ≤ R.coefficient :=
    (mul_le_mul_of_nonneg_left hg hd.le).trans_eq ((eq_div_iff hv.ne').mp he)
  have hm := hc.test_reference h hp' hz hy' hmz
  obtain ⟨hr,hP⟩ := hc.maximum p hp' z hz hm
  have hh : IsLocalMax (edgeTest R.coefficient m r (stateP p)) y := by
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with x hx
    unfold r
    rw [hc.test_eq h hp' hz hi,hc.test_eq h hp' hz hx,
      show R.test p z y - m = 0 from sub_self _,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmy hx))
      (hc.denominator h hp' hz hx).le
  have het := hc.test_eq (m := m) h hp' hz hi
  rw [show R.test p z y - m = 0 from sub_self _,zero_mul] at het
  have ha := edge_curvature (hn.stateP_smooth 0 (levels_open hy')) hr hy.1.le
    (hc.denominator h hp' hz hi) (add_pos_of_pos_of_nonneg hf (mul_nonneg hr hd.le))
    hh (sub_eq_zero.mp het) (hc.test_time h hp hn hz hy' hmt)
  exact R.edge_impossible hc.band.floor ⟨hr,hc.band.rel_bound h hp' (R.subset hz)⟩ hd hud hP ha


theorem test_nonpos (hp : p ∈ K) (hz : z ∈ R.domain) (hy : y ∈ levels) :
    R.test p z y ≤ 0 := by
  let S := K ×ˢ R.domain ×ˢ Icc (0:ℝ) 1
  have hs : IsCompact S := h.compact.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨q,u,v⟩,⟨hq,hu,hv⟩,hm⟩ := hs.exists_isMaxOn
    ⟨(p,z,y),hp,hz,Ico_subset_Icc_self hy⟩ (hc.test_cont h)
  change u ∈ R.domain at hu
  change v ∈ Icc (0:ℝ) 1 at hv
  apply le_trans (hm (show (p,z,y) ∈ S from ⟨hp,hz,Ico_subset_Icc_self hy⟩))
  change R.test q u v ≤ 0
  rcases hv.2.eq_or_lt with he|hr
  · rw [he,test,stateP_zero _ (by simp [openLevels])]
    norm_num [B]
  rcases hv.1.eq_or_lt with he|hl
  · rw [← he,hc.test_slope h hq hu zero_level,show B 0 = 1 by norm_num [B],sub_nonpos]
    exact (div_le_one (R.gap_pos.trans_le (hc.slope_margin h hq hu zero_level))).mpr
      (R.coeff_lt.le.trans (hc.slope_margin h hq hu zero_level))
  obtain ⟨Y,n,hy',hn,rfl⟩ := h.traj hq
  exact (hc.test_impossible h hy' hn hu ⟨hl,hr⟩
    (fun t => hm (show (Y t,u,v) ∈ S from ⟨(hy'.2 t).1,hu,hv⟩))
    (fun i h' => hm (show (Y 0,i,v) ∈ S from ⟨hq,h',hv⟩))
    (fun i h' => hm (show (Y 0,u,i) ∈ S from ⟨hq,hu,h'⟩))).elim

theorem lower_bound (hp : p ∈ K) (hy : y ∈ levels) :
    R.coefficient ≤ B y * stateV p y := by
  have hr : ContinuousOn (relativeLevel R.threshold p) R.domain :=
    (h.relative_cont R.threshold).comp (s := R.domain) (f := fun x => (p,x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hp,R.subset hz⟩)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,R.zero⟩ hr
  have hn := (hc.maximum p hp z hz hm).1
  have ht := hc.test_nonpos h hp hz hy
  rw [hc.test_slope h hp hz hy,sub_nonpos,
    div_le_iff₀ (R.gap_pos.trans_le (hc.slope_margin h hp hz hy))] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hn) (B_pos (levels_open hy)).le)

end Reference.Controls

def WeightedBounds (p : X d) (k M : ℝ) : Prop :=
  k ≤ B (stateZ p) ∧ ∀ y ∈ levels, k ≤ B y*stateV p y ∧ B y*stateV p y ≤ M

theorem weighted_small (d : ℝ) (hs : floorS d < sLow) (W : Window) :
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧ Small fun ε η => ∀ Y : ℝ → X d,
      Alternating W ε η Y → ∀ p ∈ closure (range Y), WeightedBounds p k M := by
  obtain ⟨R,hR⟩ := reference_exists d hs W
  refine ⟨min (levelCut d) R.coefficient,5*scaleBound d,
    lt_min (levelCut_pos hs) (R.coeff_pos hs),by have := scale_pos d; positivity,?_⟩
  refine hR.imp (fun ε η hε hη hr Y hy p hp => ?_)
  have h := hy.invariant hε hη
  have hc := hr _ hy
  exact ⟨(min_le_left _ _).trans (hc.band.sensor_cut h hp),fun _ hy =>
    ⟨(min_le_right _ _).trans (hc.lower_bound h hp hy),
      h.weighted_slope_bound hc.band.radius hp (levels_open hy)⟩⟩

end PeriodicFronts
