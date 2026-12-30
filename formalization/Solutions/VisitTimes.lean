module
public import Solutions.PreviousArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer indexing and bounded gaps of the actual arrival times
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η r L a : ℝ} {Y : ℝ → X d}

theorem two_sided_chain {α : Type*} {R : α → α → Prop}
    (hf : ∀ x, ∃ y, R x y) (hb : ∀ x, ∃ y, R y x) (x : α) :
    ∃ f : ℤ → α, f 0 = x ∧ ∀ i, R (f i) (f (i+1)) := by
  choose p hp using hf
  choose m hm using hb
  let f : ℤ → α
    | .ofNat i => p^[i] x
    | .negSucc i => m^[i+1] x
  refine ⟨f,rfl,?_⟩
  rintro (i|i)
  · change R (p^[i] x) (p^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact hp _
  cases i with
  | zero => exact hm x
  | succ i =>
    change R (m^[i+1+1] x) (m^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact hm _

namespace Passages
variable (h : Passages ε η r L Y)
include h

theorem chains (hp : PastHits (electric Y) jMinus) :
    ∃ u v : ℤ → ℝ, ∀ i, Adjacent Y r L (u i) (v i) (u (i+1)) := by
  let A := {a : ℝ // LeftArrival Y r a}
  let R : A → A → Prop := fun a c => ∃ b, Adjacent Y r L a b c
  have hf (a : A) : ∃ c, R a c := by
    obtain ⟨b,c,hc⟩ := h.next a.property
    exact ⟨⟨c,hc.arrival⟩,b,hc⟩
  have hb (c : A) : ∃ a, R a c := by
    obtain ⟨a,b,ha⟩ := h.previous hp c.property
    exact ⟨⟨a,ha.start⟩,b,ha⟩
  obtain ⟨t,_,et⟩ := h.past_right hp 0
  obtain ⟨a,ha,_⟩ := h.from_right et
  obtain ⟨u,_,hu⟩ := two_sided_chain hf hb ⟨a,t,et,ha⟩
  unfold R at hu
  choose v hv using hu
  exact ⟨fun i => u i,v,hv⟩

theorem visits (hp : PastHits (electric Y) jMinus) {W : Window}
    (hshort : W.short ≤ 1/40) (hlong : L ≤ W.long) (herr : 20*r ≤ W.error ε η) :
    Visits W ε η Y := by
  obtain ⟨u,v,hu⟩ := h.chains hp
  exact ⟨u,v,fun i => (hu i).turn h hshort hlong herr⟩

theorem future_arrival (ha : electric Y a < eL ∨ eR < electric Y a) :
    ∃ b, LeftArrival Y r b := by
  obtain ⟨t,ht⟩ : ∃ t, eR < electric Y t := by
    rcases ha with hl|hr
    · obtain ⟨b,hb,_⟩ := h.left _ hl
      exact ⟨b,field_numbers.2.2.2.2.1.trans_eq hb.endpoint.symm⟩
    exact ⟨a,hr⟩
  obtain ⟨b,hb,_⟩ := h.right _ ht
  obtain ⟨c,hc,_⟩ := h.from_left hb.left_eq
  obtain ⟨u,hu,_⟩ := h.from_right hc.endpoint
  exact ⟨u,c,hc.endpoint,hu⟩

theorem bounded_gaps (ha : LeftArrival Y r a) (t : ℝ) (ht : a ≤ t) :
    ∃ u ∈ Icc t (t+2*L), LeftArrival Y r u := by
  have he : ∀ n : ℕ, ∀ s, LeftArrival Y r s → s ≤ t → t-s ≤ (n:ℝ)/20 →
      ∃ u ∈ Icc t (t+2*L), LeftArrival Y r u := by
    intro n
    induction n with
    | zero =>
      intro s hs h₁ h₂
      obtain ⟨b,c,hc⟩ := h.next hs
      have ht' := (hc.lengths h).1
      have hL : 0 < L := by linarith [hc.upper₁]
      norm_num at h₂
      exact ⟨s,⟨by linarith,by linarith⟩,hs⟩
    | succ n ih =>
      intro s hs h₁ h₂
      obtain ⟨b,c,hc⟩ := h.next hs
      rcases le_total t c with h₃|h₃
      · exact ⟨c,⟨h₃,by linarith [hc.upper₁,hc.upper₂]⟩,hc.arrival⟩
      push_cast at h₂
      exact ih c hc.arrival h₃ (by linarith [(hc.lengths h).1,(hc.lengths h).2])
  obtain ⟨n,hn⟩ := exists_nat_gt (20*(t-a))
  exact he n a ha ht (by linarith)

end Passages
end PeriodicFronts
