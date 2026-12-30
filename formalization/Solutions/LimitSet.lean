module
public import Solutions.Companion
public import Solutions.Omega
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-!
# Connectedness and surjectivity of the forward evolution on the limit set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t : ℝ} {q : D d} {U : Evolution d} {x : X d}

theorem omega_closed (U : Evolution d) (q : D d) : IsClosed (Plan.omega U q) := by
  rw [show Plan.omega U q = {x | ClusterPt x (map (U q) atTop)} from
    Set.ext fun _ => omega_iff_cluster]
  exact isClosed_setOfPred_clusterPt

theorem omega_compact (hc : IsCompact (closure (U q '' Ici 1))) :
    IsCompact (Plan.omega U q) :=
  hc.of_isClosed_subset (omega_closed _ _) (fun _ hx => hx 1 one_pos)

theorem omega_eventually (hc : IsCompact (closure (U q '' Ici 1))) {s : Set (X d)}
    (hs : IsOpen s) (h : Plan.omega U q ⊆ s) : ∀ᶠ r in atTop, U q r ∈ s := by
  by_contra hn
  have hf : ∃ᶠ r in atTop, U q r ∉ s := not_eventually.mp hn
  obtain ⟨x,hx,hx'⟩ := (hc.inter_right hs.isClosed_compl).exists_mapClusterPt_of_frequently
    (f := U q) ((hf.and_eventually (eventually_ge_atTop (1:ℝ))).mono fun r hr =>
      ⟨subset_closure (mem_image_of_mem _ hr.2),hr.1⟩)
  exact hx.2 (h (omega_iff_cluster.mpr hx'))

theorem omega_connected (hc : IsCompact (closure (U q '' Ici 1)))
    (h : ContinuousOn (U q) (Ioi 0)) : IsConnected (Plan.omega U q) := by
  constructor
  · have he : ∀ᶠ r in atTop, U q r ∈ closure (U q '' Ici 1) :=
      (eventually_ge_atTop (1:ℝ)).mono fun _ hr => subset_closure (mem_image_of_mem _ hr)
    obtain ⟨x,_,hx⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
    exact ⟨x,omega_iff_cluster.mpr hx⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (omega_closed _ _)]
  intro s t hs ht hst hd
  obtain ⟨u,v,hu,hv,hsu,htv,hd'⟩ := normal_separation hs ht hd
  obtain ⟨a,ha⟩ := eventually_atTop.mp (omega_eventually hc (hu.union hv)
    (hst.trans (union_subset_union hsu htv)))
  let b := max 1 a
  have hb : 0 < b := lt_max_of_lt_left one_pos
  have hi : U q '' Ici b ⊆ u ∪ v :=
    image_subset_iff.mpr fun _ hr => ha _ ((le_max_right _ _).trans hr)
  have hj := isPreconnected_Ici.image _ (h.mono (Ici_subset_Ioi.mpr hb))
  rcases hj.subset_or_subset hu hv hd' hi with hm|hm
  · left
    intro x hx
    refine (hst hx).resolve_right fun hxt => ?_
    have hf := (omega_iff_cluster.mp hx).frequently (hv.mem_nhds (htv hxt))
    obtain ⟨r,hr,hr'⟩ := frequently_atTop.mp hf b
    exact disjoint_left.mp hd' (hm (mem_image_of_mem _ hr)) hr'
  · right
    intro x hx
    refine (hst hx).resolve_left fun hxs => ?_
    have hf := (omega_iff_cluster.mp hx).frequently (hu.mem_nhds (hsu hxs))
    obtain ⟨r,hr,hr'⟩ := frequently_atTop.mp hf b
    exact disjoint_left.mp hd' hr' (hm (mem_image_of_mem _ hr))

theorem omega_of_sequence {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (h : Tendsto (fun i => U q (a i)) atTop (𝓝 x)) : x ∈ Plan.omega U q :=
  omega_iff_cluster.mpr (MapClusterPt.of_comp ha h.mapClusterPt)

theorem Plan.Flow.zero (h : Flow ε η U) (x : X d) : U (base x) 0 = x :=
  ((h.1 _).1.2.2 x rfl).1

theorem Plan.Flow.omega_forward (h : Flow ε η U) (hx : x ∈ Plan.omega U q)
    (ht : 0 ≤ t) : U (base x) t ∈ Plan.omega U q := by
  rcases ht.eq_or_lt with ht|ht
  · rwa [← ht,h.zero]
  obtain ⟨a,ha,he⟩ := omega_sequence hx
  apply omega_of_sequence (tendsto_atTop_add_const_right _ t ha)
  refine (((h.2.2.1 _ ht).tendsto _).comp (((continuous_base d).tendsto _).comp he)).congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  exact h.2.2.2.1 q _ _ hn ht.le

theorem Plan.Flow.omega_back (h : Flow ε η U) (hc : IsCompact (closure (U q '' Ici 1)))
    (hx : x ∈ Plan.omega U q) (ht : 0 < t) :
    ∃ y ∈ Plan.omega U q, U (base y) t = x := by
  obtain ⟨a,ha,he⟩ := omega_sequence hx
  let b (i : ℕ) := a i + (-t)
  have hb : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _ ha
  have hm : ∀ᶠ i in atTop, U q (b i) ∈ closure (U q '' Ici 1) :=
    (hb.eventually (eventually_ge_atTop 1)).mono fun _ hi => subset_closure (mem_image_of_mem _ hi)
  obtain ⟨y,_,φ,hφ,hy⟩ := hc.tendsto_subseq' hm.frequently
  have hf := hb.comp hφ.tendsto_atTop
  refine ⟨y,omega_of_sequence hf hy,?_⟩
  refine tendsto_nhds_unique (((h.2.2.1 _ ht).tendsto _).comp
    (((continuous_base d).tendsto _).comp hy)) ((he.comp hφ.tendsto_atTop).congr' ?_)
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
  exact (congrArg (U q) (show a (φ n) = b (φ n)+t by simp [b])).trans
    (h.2.2.2.1 q _ _ hn ht.le).symm

end PeriodicFronts
