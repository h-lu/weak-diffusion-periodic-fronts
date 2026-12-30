module
public import Solutions.VisitTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time translates of a complete trajectory and first hits in a bounded time

Use the product topology on all time sections. The evolution law at
each positive increment is closed. Its limit is therefore a classical
trajectory by the positive-time charts of the Cauchy theorem.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η r L a : ℝ} {Y : ℝ → X d} {K : Set (X d)} {U : Evolution d}

def translates (Y : ℝ → X d) (u : ℝ) (t : ℝ) := Y (u+t)

theorem compact_translates (hK : IsCompact K) (hy : ∀ t, Y t ∈ K) :
    IsCompact (closure (range (translates Y))) := by
  have hc : IsCompact {Z : ℝ → X d | ∀ t, Z t ∈ K} :=
    isCompact_pi_infinite (s := fun _ => K) (fun _ => hK)
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr (fun u t => hy (u+t))) hc.isClosed)

theorem EntirePath.closed (h : EntirePath U Y) (hf : Flow ε η U)
    {Z : ℝ → X d} (hz : Z ∈ closure (range (translates Y))) : EntirePath U Z := by
  intro s t ht
  let f := fun W : ℝ → X d => W (s+t)
  let g := fun W : ℝ → X d => U (base (W s)) t
  have he : EqOn f g (range (translates Y)) := by
    rintro _ ⟨a,rfl⟩
    change Y (a+(s+t)) = U (base (Y (a+s))) t
    rw [← add_assoc]
    exact h _ _ ht
  exact he.closure (continuous_apply _) ((hf.2.2.1 _ ht).comp
    ((continuous_base _).comp (continuous_apply _))) hz

theorem translated_range {Z : ℝ → X d} (hz : Z ∈ closure (range (translates Y))) :
    range Z ⊆ closure (range Y) := by
  rintro _ ⟨t,rfl⟩
  have hm : MapsTo (fun W : ℝ → X d => W t) (range (translates Y)) (range Y) := by
    rintro _ ⟨s,rfl⟩
    exact mem_range_self (s+t)
  exact hm.closure (continuous_apply _) hz

theorem Plan.CompleteIn.entire (h : CompleteIn ε η K Y) (hf : Flow ε η U) :
    EntirePath U Y := fun s t ht => (hf.2.2.2.2 _ h.1 s t ht.le).symm

theorem Invariant.closure_path (hk : Invariant ε η K) (h : CompleteIn ε η K Y)
    (hf : Flow ε η U) {Z : ℝ → X d} (hz : Z ∈ closure (range (translates Y))) :
    CompleteIn ε η (closure (range Y)) Z := by
  have hi : closure (range Y) ⊆ K :=
    closure_minimal (range_subset_iff.mpr (fun t => (h.2 t).1)) hk.compact.isClosed
  refine ⟨((h.entire hf).closed hf hz).classical hf,fun t => ?_⟩
  have ht := translated_range hz (mem_range_self t)
  obtain ⟨W,hw,he⟩ := hk.through _ (hi ht)
  exact ⟨ht,he ▸ (hw.2 0).2⟩

theorem Invariant.range_closure (hk : Invariant ε η K) (h : CompleteIn ε η K Y) :
    Invariant ε η (closure (range Y)) := by
  have hi : closure (range Y) ⊆ K :=
    closure_minimal (range_subset_iff.mpr (fun t => (h.2 t).1)) hk.compact.isClosed
  refine ⟨hk.visc,hk.relax,hk.compact.of_isClosed_subset isClosed_closure hi,?_⟩
  let e := fun W : ℝ → X d => W 0
  have hc := (compact_translates hk.compact (fun t => (h.2 t).1)).image (f := e) (continuous_apply _)
  have hm : range Y ⊆ e '' closure (range (translates Y)) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨translates Y t,subset_closure (mem_range_self t),by simp [e,translates]⟩
  intro p hp
  obtain ⟨Z,hz,he⟩ := closure_minimal hm hc.isClosed hp
  exact ⟨Z,hk.closure_path h (physical_flow _ hk.visc hk.relax) hz,he⟩

def soonLeft (hε : 0 < ε) (hη : 0 < η) (K : Set (X d)) (L : ℝ) : Set (X d) :=
  {p | p ∈ K ∧ ∃ t ∈ Icc (1:ℝ) (1+2*L), stateField (evolveX hε hη (base p) t) = jMinus}

theorem Invariant.soon_closed (h : Invariant ε η K) (L : ℝ) :
    IsClosed (soonLeft h.visc h.relax K L) := by
  let f := fun z : X d × ℝ => stateField (evolveX h.visc h.relax (base z.1) z.2)
  let D := K ×ˢ Icc (1:ℝ) (1+2*L)
  have hd : IsCompact D := h.compact.prod isCompact_Icc
  have hc : ContinuousOn f D := by
    intro z hz
    exact ContinuousAt.continuousWithinAt (((stateField_cont d).tendsto _).comp
      (evolveX_tendsto h.visc h.relax (one_pos.trans_le hz.2.1)
        (((continuous_base _).comp continuous_fst).tendsto z) (continuous_snd.tendsto z)))
  have hs : IsCompact (D ∩ f ⁻¹' {jMinus}) := hd.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hd.isClosed isClosed_singleton) inter_subset_left
  have he : soonLeft h.visc h.relax K L = Prod.fst '' (D ∩ f ⁻¹' {jMinus}) := by
    ext p
    constructor
    · rintro ⟨hp,t,ht,he⟩
      exact ⟨(p,t),⟨⟨hp,ht⟩,he⟩,rfl⟩
    rintro ⟨⟨q,t⟩,⟨⟨hp,ht⟩,he⟩,rfl⟩
    exact ⟨hp,t,ht,he⟩
  rw [he]
  exact (hs.image continuous_fst).isClosed

end PeriodicFronts
