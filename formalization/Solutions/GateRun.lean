module
public import Solutions.Doors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrival from the opposite outer region

Reversals are allowed before the final jump. Once the intermediate
level has been reached, the field is strictly increasing in the oriented
coordinates up to the arrival. The unique zero is transverse.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η τ a b c u r l j T : ℝ} {G E s : ℝ → ℝ}

structure GateRun (E s : ℝ → ℝ) (j L a b r : ℝ) : Prop where
  later : a < b
  endpoint : E b = j
  transverse : 0 < deriv E b
  first : ∀ t ∈ Ico a b, E t < j
  close : |s b - L| ≤ 20*r
  zero : ∃ u ∈ Ioo a b, E u = 0 ∧ 0 < deriv E u ∧
    (∀ t ∈ Ico a u, E t < 0) ∧ ∀ t ∈ Ioc u b, 0 < E t

theorem GateRun.unique {b' : ℝ} (h : GateRun E s j l a b r) (h' : GateRun E s j l a b' r) :
    b = b' := by
  rcases lt_trichotomy b b' with he|he|he
  · exact False.elim ((h'.first b ⟨h.later.le,he⟩).ne h.endpoint)
  · exact he
  exact False.elim ((h.first b' ⟨h'.later.le,he⟩).ne h'.endpoint)

theorem LegLaws.gate_run (h : LegLaws ε η τ G E s) (hr : DoorSize r)
    (hf : FastBox ε η r) (hd : Door G l j r) (ha : τ ≤ a) (hl : E a < l)
    (ht : a ≤ T) (he : -(1/10) ≤ E T)
    (hs : ∀ t, a ≤ t → G l - 20*r ≤ s t) :
    ∃ b, GateRun E s j (G l) a b r ∧ b ≤ T+1 := by
  obtain ⟨c,hc,ec,h₁,_⟩ := h.first_gate ha ht (hl.trans hd.fold) he
  obtain ⟨u,hu,eu,_,h₂⟩ := h.first_gate ha hc.1.le hl (hd.fold.le.trans_eq ec.symm)
  have hu' := ha.trans hu.1.le
  have hc' := ha.trans hc.1.le
  have hb : ∀ t ∈ Icc u c, E t ≤ -(1/10) := by
    intro t ht
    rcases ht.2.eq_or_lt with e|e
    · rw [e,ec]
    exact (h₁ _ ⟨hu.1.le.trans ht.1,e⟩).le
  have ho := h.compress _ _ hu' hu.2 (1/10) (by norm_num) hb
  have h₃ : s c ≤ G l + 2*r := by linarith only [h₂,ho,hf.visc,h.visc]
  have hj : E c < j := by linarith [hd.arrival.1]
  have hj' : j-E c ≤ 4 := by linarith [hd.arrival.2]
  obtain ⟨b,hb',eb,h₄,hv,_,ht'⟩ := h.fast_hit hf hc' hj hj' (fun z hz =>
    (show s c + 2*r ≤ G l + 5*r by linarith only [h₃,hr.pos]).trans
      (hd.gap _ ⟨ec.ge.trans hz.1,hz.2⟩))
  have hab := hc.1.trans hb'.1
  obtain ⟨v,hv',ev,h₅,_⟩ := h.first_gate hc' hb'.1.le
    (show E c < 0 by linarith) (hd.arrival.1.le.trans_eq eb.symm)
  have hlow : ∀ t ∈ Ico a v, E t < 0 := by
    intro t ht
    rcases lt_or_ge t c with en|en
    · exact (h₁ _ ⟨ht.1,en⟩).trans (by norm_num)
    exact h₅ _ ⟨en,ht.2⟩
  refine ⟨b,⟨hab,eb,hv b (right_mem_Icc.mpr hb'.1.le),?_,?_,
    v,⟨hc.1.trans hv'.1,hv'.2.lt_of_ne ?_⟩,ev,hv v (Ioc_subset_Icc_self hv'),hlow,?_⟩,?_⟩
  · intro t ht
    rcases lt_or_ge t c with en|en
    · exact (h₁ _ ⟨ht.1,en⟩).trans (by linarith [hd.arrival.1])
    exact h₄ _ ⟨en,ht.2⟩
  · rw [abs_le]
    constructor <;> linarith only [hs b hab.le,h₃,(abs_le.mp ht').2,hr.pos]
  · intro e
    rw [e,eb] at ev
    exact hd.arrival.1.ne' ev
  · intro t ht
    obtain ⟨w,hw,hw'⟩ := exists_deriv_eq_slope E ht.1 (h.cont (hc'.trans hv'.1.le) _)
      (fun z hz => (h.field z ((hc'.trans hv'.1.le).trans hz.1.le)).differentiableAt.differentiableWithinAt)
    have hp := hv w ⟨hv'.1.le.trans hw.1.le,hw.2.le.trans ht.2⟩
    rw [hw',ev,sub_zero] at hp
    exact (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hp
  linarith only [hb'.2,hc.2,hr.small]

theorem GateRun.duration (h : GateRun E s j l a b r)
    (hr : DoorSize r) (hf : FastBox ε η r)
    (hm : |s b-s a| ≤ 15*(b-a)+4*ε) (ha : l+1-20*r ≤ s a) :
    1/40 ≤ b-a := by
  linarith only [(abs_le.mp h.close).2,(abs_le.mp hm).1,ha,hr.small,hf.visc]

end PeriodicFronts
