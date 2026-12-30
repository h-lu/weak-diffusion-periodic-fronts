module
public import Solutions.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Independent small parameter rectangles

The filter is the product of the two right-hand filters. A single
vanishing tolerance is extracted from estimates at fixed precision
without prescribing any relation between the two parameters.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Plan
open Set Filter Real
open scoped Topology
set_option autoImplicit false
variable {d ε η ρ : ℝ} {P R : ℝ → ℝ → Prop}

def quadrant : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)

theorem small_iff : Small P ↔ ∀ᶠ z in quadrant, P z.1 z.2 := by
  change Small P ↔ {z : ℝ × ℝ | P z.1 z.2} ∈ quadrant
  rw [quadrant,mem_prod_iff]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨_,Ioo_mem_nhdsGT ha,_,Ioo_mem_nhdsGT hb,fun z hz =>
      h _ _ ⟨hz.1.1,hz.1.2,hz.2.1,hz.2.2⟩⟩
  rintro ⟨s,hs,t,ht,h⟩
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  exact ⟨a,b,ha,hb,fun u v he => h (show (u,v) ∈ s ×ˢ t from
    ⟨ha' ⟨he.1,he.2.1⟩,hb' ⟨he.2.2.1,he.2.2.2⟩⟩)⟩

theorem Small.ev (h : Small P) : ∀ᶠ z in quadrant, P z.1 z.2 := small_iff.mp h

theorem positive_params : ∀ᶠ z in quadrant, 0 < z.1 ∧ 0 < z.2 :=
  (small_iff (P := fun u v => 0 < u ∧ 0 < v)).mp ⟨1,1,one_pos,one_pos,fun _ _ he => ⟨he.1,he.2.2.1⟩⟩

theorem visc_zero : Tendsto Prod.fst quadrant (𝓝 (0 : ℝ)) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem relax_zero : Tendsto Prod.snd quadrant (𝓝 (0 : ℝ)) :=
  tendsto_snd.mono_right nhdsWithin_le_nhds

theorem Small.and (hp : Small P) (hr : Small R) : Small (fun u v => P u v ∧ R u v) :=
  small_iff.mpr (hp.ev.and hr.ev)

theorem Small.imp (hp : Small P) (h : ∀ u v, 0 < u → 0 < v → P u v → R u v) : Small R := by
  apply small_iff.mpr
  filter_upwards [positive_params,hp.ev] with z hz he
  exact h _ _ hz.1 hz.2 he

theorem Approach.tendsto {u v : ℕ → ℝ} (h : Approach u v) :
    Tendsto (fun i => (u i,v i)) atTop quadrant :=
  (tendsto_nhdsWithin_iff.mpr ⟨h.2.1,Eventually.of_forall fun i => (h.1 i).1⟩).prodMk
    (tendsto_nhdsWithin_iff.mpr ⟨h.2.2,Eventually.of_forall fun i => (h.1 i).2⟩)

theorem Small.along {u v : ℕ → ℝ} (hp : Small P) (h : Approach u v) :
    ∀ᶠ i in atTop, P (u i) (v i) := h.tendsto.eventually hp.ev

theorem small_of_sequences
    (h : ∀ u v : ℕ → ℝ, Approach u v → ∀ᶠ i in atTop, P (u i) (v i)) : Small P := by
  by_contra hn
  unfold Small at hn
  push Not at hn
  let r := fun i : ℕ => (1 : ℝ)/(i+1)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  choose u v he hf using fun i => hn (r i) (r i) (hr i) (hr i)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Approach u v := ⟨fun i => ⟨(he i).1,(he i).2.2.1⟩,
    squeeze_zero (fun i => (he i).1.le) (fun i => (he i).2.1.le) ht,
    squeeze_zero (fun i => (he i).2.2.1.le) (fun i => (he i).2.2.2.le) ht⟩
  obtain ⟨i,hi⟩ := (h u v ha).exists
  exact hf i hi

theorem Vanishes.tendsto {r : ℝ → ℝ → ℝ} (h : Vanishes r) :
    Tendsto (fun z => r z.1 z.2) quadrant (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [(h δ hδ).ev] with z hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
  exact hz.2

theorem vanishing_choice {A : ℝ → ℝ → ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → Small (fun u v => ∃ r ∈ Ioo (0:ℝ) δ, A u v r)) :
    ∃ r, Vanishes r ∧ Small (fun u v => A u v (r u v)) := by
  classical
  let S := fun u v => {r : ℝ | 0 < r ∧ A u v r}
  have he (u v : ℝ) (hu : 0 < u) (hs : (S u v).Nonempty) :
      ∃ r ∈ S u v, r < sInf (S u v)+u :=
    exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hu)
  choose! r hr hr' using he
  refine ⟨r,fun δ hδ => small_iff.mpr ?_,small_iff.mpr ?_⟩
  · filter_upwards [positive_params,(h (δ/2) (half_pos hδ)).ev,
      visc_zero.eventually_lt_const (half_pos hδ)] with z hz hw hu
    obtain ⟨a,ha,ha'⟩ := hw
    have hs : a ∈ S z.1 z.2 := ⟨ha.1,ha'⟩
    have hl : sInf (S z.1 z.2) ≤ a := csInf_le ⟨0,fun _ h => h.1.le⟩ hs
    exact ⟨(hr _ _ hz.1 ⟨a,hs⟩).1.le,by linarith only [hr' _ _ hz.1 ⟨a,hs⟩,hl,hu,ha.2]⟩
  filter_upwards [positive_params,(h 1 one_pos).ev] with z hz hw
  obtain ⟨a,ha,ha'⟩ := hw
  exact (hr _ _ hz.1 ⟨a,ha.1,ha'⟩).2

theorem slab_small (hS : floorS d ≤ sHigh) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) :
    Small fun u v => ∀ K : Set (X d), Invariant u v K → Slab K ρ := by
  apply small_iff.mpr
  have h₁ : 4*0 < ρ*separation d ρ := by rw [mul_zero]; exact mul_pos hρ (separation_pos d hρ)
  filter_upwards [(visc_zero.const_mul 4).eventually_lt_const h₁,
    (relax_zero.const_mul 500).eventually_lt_const (by rw [mul_zero]; exact sq_pos_of_pos hρ)]
    with z hu hv K hk
  exact hk.slab hS hρ hρ' hu hv

end PeriodicFronts.Plan
