module
public import Solutions.PathClosure
import Mathlib.Tactic.Linarith

/-!
# Existence of a complete alternating trajectory in an outer limit set
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η r L a : ℝ} {K A : Set (X d)} {Y : ℝ → X d}

theorem Plan.CompleteIn.mono (h : CompleteIn ε η A Y) (ha : A ⊆ K) :
    CompleteIn ε η K Y := ⟨h.1,fun t => ⟨ha (h.2 t).1,(h.2 t).2⟩⟩

theorem Invariant.soon_past (h : Invariant ε η K) (hy : CompleteIn ε η A Y)
    (ha : A ⊆ soonLeft h.visc h.relax K L) : PastHits (electric Y) jMinus := by
  intro t
  let s := t-(2+2*L)
  obtain ⟨_,u,hu,he⟩ := ha (hy.2 s).1
  rw [evolveX_complete h.visc h.relax hy.1 _ (zero_le_one.trans hu.1)] at he
  exact ⟨s+u,by unfold s; linarith [hu.2],he⟩

theorem Invariant.soon_future (h : Invariant ε η K) (hy : CompleteIn ε η K Y)
    (hp : Passages ε η r L Y) (ha : LeftArrival Y r a)
    {t : ℝ} (ht : a ≤ t) : Y t ∈ soonLeft h.visc h.relax K L := by
  obtain ⟨u,hu,he⟩ := hp.bounded_gaps ha (t+1) (ht.trans (le_add_of_nonneg_right zero_le_one))
  have hu' : 1 ≤ u-t := by linarith [hu.1]
  refine ⟨(hy.2 t).1,u-t,⟨hu',by linarith [hu.2]⟩,?_⟩
  rw [evolveX_complete h.visc h.relax hy.1 _ (zero_le_one.trans hu'),add_sub_cancel]
  exact he.eq

theorem Invariant.limit_passages (h : Invariant ε η K) (hy : CompleteIn ε η K Y)
    (hp : Passages ε η r L Y) (ha : LeftArrival Y r a) :
    ∃ Z, CompleteIn ε η K Z ∧ closure (range Z) ⊆ soonLeft h.visc h.relax K L := by
  have hk := compact_translates h.compact (fun t => (hy.2 t).1)
  have he : ∀ᶠ u in atTop, translates Y u ∈ closure (range (translates Y)) :=
    Eventually.of_forall fun _ => subset_closure (mem_range_self _)
  obtain ⟨Z,hz,hz'⟩ := hk.exists_mapClusterPt_of_frequently he.frequently
  have hr : closure (range Y) ⊆ K :=
    closure_minimal (range_subset_iff.mpr (fun t => (hy.2 t).1)) h.compact.isClosed
  refine ⟨Z,(h.closure_path hy (physical_flow _ h.visc h.relax) hz).mono hr,
    closure_minimal (range_subset_iff.mpr ?_) (h.soon_closed _)⟩
  intro t
  let e : (ℝ → X d) → X d := fun W => W t
  have hc : IsClosed (e ⁻¹' soonLeft h.visc h.relax K L) :=
    (h.soon_closed L).preimage (continuous_apply t)
  apply hc.mem_of_mapClusterPt hz'
  filter_upwards [eventually_ge_atTop (a-t)] with u hu
  exact h.soon_future hy hp ha (show a ≤ u+t by linarith)

theorem Invariant.alternating (h : Invariant ε η K)
    (hp : ∀ Y, CompleteIn ε η K Y → Passages ε η r L Y) (hn : ¬BetweenFolds K)
    {W : Window} (hshort : W.short ≤ 1/40) (hlong : L ≤ W.long)
    (herr : 20*r ≤ W.error ε η) :
    ∃ Y : ℝ → X d, Alternating W ε η Y ∧ range Y ⊆ K := by
  unfold BetweenFolds at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  obtain ⟨Y,hy,rfl⟩ := h.through _ hx
  have hf : electric Y 0 < eL ∨ eR < electric Y 0 :=
    or_iff_not_imp_left.mpr (fun h' => lt_of_not_ge (fun hv => he ⟨le_of_not_gt h',hv⟩))
  obtain ⟨a,ha⟩ := (hp _ hy).future_arrival hf
  obtain ⟨Z,hz,hm⟩ := h.limit_passages hy (hp _ hy) ha
  have hi := h.range_closure hz
  have hh : closure (range Z) ⊆ K := fun _ hw => (hm hw).1
  have hz' : CompleteIn ε η (closure (range Z)) Z :=
    ⟨hz.1,fun t => ⟨subset_closure (mem_range_self t),(hz.2 t).2⟩⟩
  have hv (V : ℝ → X d) (hV : CompleteIn ε η (closure (range Z)) V) :
      Visits W ε η V := (hp _ (hV.mono hh)).visits (h.soon_past hV hm) hshort hlong herr
  refine ⟨Z,⟨hi.compact,hz',hv _ hz',?_⟩,subset_closure.trans hh⟩
  intro p h₁
  obtain ⟨V,hV,he⟩ := hi.through _ h₁
  exact ⟨V,hV,he,hv _ hV⟩

end PeriodicFronts
