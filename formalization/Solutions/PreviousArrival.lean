module
public import Solutions.Passages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent arrivals in both time directions

A section can be visited more than once on a leg. To obtain the
predecessor of a genuine left arrival, bracket the preceding right hit
by the last visits to the two sections, then take first hits forward.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η r L a b c x : ℝ} {Y : ℝ → X d} {f : ℝ → ℝ}

def PastHits (f : ℝ → ℝ) (x : ℝ) := ∀ t : ℝ, ∃ s : ℝ, s < t ∧ f s = x

theorem PastHits.last (h : PastHits f x) (hc : Continuous f) (ha : f a ≠ x) :
    ∃ t < a, f t = x ∧ ∀ s ∈ Ioc t a, f s ≠ x := by
  obtain ⟨u,hu,he⟩ := h a
  have hk : IsCompact (Icc u a ∩ {s | f s = x}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hk.exists_isGreatest ⟨u,left_mem_Icc.mpr hu.le,he⟩
  refine ⟨t,ht.2.lt_of_ne (by rintro rfl; exact ha ht'),ht',?_⟩
  exact fun s hs h' => hs.1.not_ge (hm ⟨⟨ht.1.trans hs.1.le,hs.2⟩,h'⟩)

theorem arrivals_order : jMinus < jPlus :=
  field_numbers.2.1.trans (outer_signs.1.trans (outer_signs.2.trans field_numbers.2.2.2.2.1))

def LeftArrival (Y : ℝ → X d) (r a : ℝ) :=
  ∃ z, electric Y z = jPlus ∧ ToLeft Y z a r

theorem LeftArrival.eq (h : LeftArrival Y r a) : electric Y a = jMinus := by
  obtain ⟨_,_,h⟩ := h
  exact h.left_eq

theorem LeftArrival.close (h : LeftArrival Y r a) : |sensor Y a - sHigh| ≤ 20*r := by
  obtain ⟨_,_,h⟩ := h
  exact h.left_close

theorem LeftArrival.slope (h : LeftArrival Y r a) (hc : ClassicalOn ε η univ Y) :
    deriv (electric Y) a < 0 := by
  obtain ⟨_,_,h⟩ := h
  exact h.left_transverse hc

structure Adjacent (Y : ℝ → X d) (r L a b c : ℝ) : Prop where
  start : LeftArrival Y r a
  onward : ToRight Y a b r
  back : ToLeft Y b c r
  upper₁ : b-a ≤ L
  upper₂ : c-b ≤ L

theorem Adjacent.arrival (h : Adjacent Y r L a b c) : LeftArrival Y r c :=
  ⟨b,h.onward.endpoint,h.back⟩

theorem Adjacent.lengths (h : Adjacent Y r L a b c) (hp : Passages ε η r L Y) :
    1/40 ≤ b-a ∧ 1/40 ≤ c-b := by
  have hl := hp.modulus _ _ h.onward.later.le
  have hr := hp.modulus _ _ h.back.later.le
  refine ⟨h.onward.duration hp.doors hp.fast hl ?_,
    h.back.duration hp.doors hp.fast (by rwa [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]) ?_⟩
  · linarith only [(abs_le.mp h.start.close).1,band_width]
  rw [Pi.neg_apply]
  linarith only [(abs_le.mp h.onward.close).2,band_width]

theorem Adjacent.turn (h : Adjacent Y r L a b c) (hp : Passages ε η r L Y)
    {W : Window} (hshort : W.short ≤ 1/40) (hlong : L ≤ W.long)
    (hδ : 20*r ≤ W.error ε η) : Turn W ε η Y a b c := by
  have hh := h.lengths hp
  exact ⟨⟨hshort.trans hh.1,h.upper₁.trans hlong⟩,⟨hshort.trans hh.2,h.upper₂.trans hlong⟩,
    h.start.eq,h.start.slope hp.classical,h.onward.endpoint,h.onward.transverse,
    h.back.left_eq,h.back.left_transverse hp.classical,
    fun _ ht => h.onward.first _ (Ioo_subset_Ico_self ht),
    fun _ ht => h.back.left_first (Ioo_subset_Ico_self ht),
    h.start.close.trans hδ,h.onward.close.trans hδ,h.back.left_close.trans hδ⟩

namespace Passages
variable (h : Passages ε η r L Y)
include h

theorem from_left (he : electric Y a = jMinus) : ∃ b, ToRight Y a b r ∧ b-a ≤ L :=
  h.left _ (he.trans_lt field_numbers.2.1)

theorem from_right (he : electric Y b = jPlus) : ∃ c, ToLeft Y b c r ∧ c-b ≤ L :=
  h.right _ (field_numbers.2.2.2.2.1.trans_eq he.symm)

theorem next (ha : LeftArrival Y r a) : ∃ b c, Adjacent Y r L a b c := by
  obtain ⟨b,hb,ht⟩ := h.from_left ha.eq
  obtain ⟨c,hc,ht'⟩ := h.from_right hb.endpoint
  exact ⟨b,c,ha,hb,hc,ht,ht'⟩

theorem past_right (hp : PastHits (electric Y) jMinus) : PastHits (electric Y) jPlus := by
  intro t
  obtain ⟨u,hu,he⟩ := hp (t-L)
  obtain ⟨v,hv,ht⟩ := h.from_left he
  exact ⟨v,by linarith,hv.endpoint⟩

theorem previous (hp : PastHits (electric Y) jMinus) (ha : LeftArrival Y r a) :
    ∃ b c, Adjacent Y r L b c a := by
  obtain ⟨v,hv,hva⟩ := ha
  obtain ⟨u,hu,eu,hn⟩ := hp.last h.classical.field_cont (hv.trans_ne arrivals_order.ne')
  obtain ⟨w,hw,ew,hm⟩ := (h.past_right hp).last h.classical.field_cont (eu.trans_ne arrivals_order.ne)
  obtain ⟨b,hb,_⟩ := h.from_right ew
  have hbu : b ≤ u := le_of_not_gt fun he => (hb.left_first ⟨hw.le,he⟩).ne eu.symm
  have hb' : LeftArrival Y r b := ⟨w,ew,hb⟩
  obtain ⟨c,z,hz⟩ := h.next hb'
  have huc : u < c := lt_of_not_ge fun he =>
    hm _ ⟨hb.later.trans hz.onward.later,he⟩ hz.onward.endpoint
  have hcv : c ≤ v := le_of_not_gt fun he =>
    (hz.onward.first _ ⟨hbu.trans hu.le,he⟩).ne hv
  have hvz : v < z := lt_of_not_ge fun he =>
    hn _ ⟨huc.trans hz.back.later,he⟩ hz.back.left_eq
  have hza : z = a := by
    rcases lt_trichotomy z a with e|e|e
    · exact False.elim ((hva.left_first ⟨hvz.le,e⟩).ne hz.back.left_eq.symm)
    · exact e
    exact False.elim ((hz.back.left_first ⟨hcv.trans hva.later.le,e⟩).ne hva.left_eq.symm)
  exact ⟨b,c,hza ▸ hz⟩

end Passages
end PeriodicFronts
