module
public import Solutions.LegLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fast crossings and confinement on the increasing branch
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {ε η τ a b x y r : ℝ} {G E s : ℝ → ℝ}

structure FastBox (ε η r : ℝ) : Prop where
  pos : 0 < r
  visc : 8*ε ≤ r
  relax : 600*η < r^2

theorem fast_small (hr : 0 < r) : Small (fun ε η => FastBox ε η r) := by
  refine ⟨r/8,r^2/600,by positivity,by positivity,fun u v h => ⟨hr,?_,?_⟩⟩
  · linarith [h.2.1]
  linarith [h.2.2.2]

namespace LegLaws
variable (h : LegLaws ε η τ G E s)
include h

theorem cont (ha : τ ≤ a) (b : ℝ) : ContinuousOn E (Icc a b) :=
  fun t ht => (h.field t (ha.trans ht.1)).continuousAt.continuousWithinAt

theorem at_up (ha : τ ≤ a) (hd : 0 ≤ deriv E a) : s a ≤ G (E a) := by
  rw [(h.field a ha).deriv,beta,le_div_iff₀ h.relax,zero_mul] at hd
  linarith

theorem first_gate (ha : τ ≤ a) (hab : a ≤ b) (hx : E a < x) (hb : x ≤ E b) :
    ∃ t ∈ Ioc a b, E t = x ∧ (∀ z ∈ Ico a t, E z < x) ∧ s t ≤ G x := by
  obtain ⟨t,ht,he,hl,hd⟩ := first_up (h.cont ha b) hab hx hb
  have hv := ha.trans ht.1.le
  exact ⟨t,ht,he,hl,(h.at_up hv (hd _ (h.field t hv).differentiableAt.hasDerivAt)).trans_eq
    (congrArg G he)⟩

theorem short_change (hf : FastBox ε η r) (ha : τ ≤ a) (hb : b ∈ Icc a (a+r/30)) :
    |s b-s a| ≤ r := (h.modulus _ _ ha hb.1).trans (by linarith [hb.2,hf.visc])

theorem fast_rate (hf : FastBox ε η r) (ha : τ ≤ a) (hb : b ∈ Icc a (a+r/30))
    (hg : s a + 2*r ≤ G (E b)) : r/(5*η) ≤ deriv E b := by
  have hh := (abs_le.mp (h.short_change hf ha hb)).2
  rw [(h.field b (ha.trans hb.1)).deriv,beta]
  have := h.relax
  field_simp
  linarith

theorem fast_increasing (hf : FastBox ε η r) (ha : τ ≤ a) (hb : b ∈ Icc a (a+r/30))
    (hy : ∀ t ∈ Icc a b, E t ≤ y)
    (hg : ∀ z ∈ Icc (E a) y, s a + 2*r ≤ G z) :
    (∀ t ∈ Icc a b, r/(5*η) ≤ deriv E t) ∧
    (∀ t ∈ Ioc a b, E a < E t) := by
  have hr : 0 < r/(5*η) := div_pos hf.pos (mul_pos (by norm_num) h.relax)
  have he (t : ℝ) (ht : t ∈ Ioc a b) : E a < E t := by
    refine above_barrier (h.cont ha t) ht.1 le_rfl ?_
    intro u hu he
    have hv := Icc_subset_Icc_right ht.2 hu
    exact ⟨_,(h.field u (ha.trans hu.1)).differentiableAt.hasDerivAt,
      hr.trans_le (h.fast_rate hf ha (Icc_subset_Icc_right hb.2 hv) (hg _ ⟨he.ge,hy _ hv⟩))⟩
  refine ⟨fun t ht => h.fast_rate hf ha (Icc_subset_Icc_right hb.2 ht)
    (hg _ ⟨?_,hy _ ht⟩),he⟩
  rcases ht.1.eq_or_lt with h|h
  · exact (congrArg E h).le
  exact (he _ ⟨h,ht.2⟩).le

theorem fast_overshoot (hf : FastBox ε η r) (ha : τ ≤ a) (hw : y-E a ≤ 4)
    (hg : ∀ z ∈ Icc (E a) y, s a + 2*r ≤ G z) :
    ∃ b ∈ Icc a (a+r/30), y < E b := by
  by_contra! hh
  have hi := hf.pos
  have hb : a < a+r/30 := by linarith
  have he := (h.fast_increasing hf ha (right_mem_Icc.mpr hb.le) hh hg).1
  have hv := rate_lower hb (h.cont ha _) (H := r/(5*η)) fun t ht =>
    ⟨_,(h.field _ (ha.trans ht.1.le)).differentiableAt.hasDerivAt,he _ (Ioo_subset_Icc_self ht)⟩
  have hm : r/(5*η)*(a+r/30-a) ≤ 4 :=
    hv.trans (by linarith [hh _ (right_mem_Icc.mpr hb.le)])
  have := h.relax
  field_simp at hm
  linarith [hf.relax]

theorem fast_hit (hf : FastBox ε η r) (ha : τ ≤ a) (hy : E a < y) (hw : y-E a ≤ 4)
    (hg : ∀ z ∈ Icc (E a) y, s a + 2*r ≤ G z) :
    ∃ b ∈ Ioc a (a+r/30), E b = y ∧ (∀ t ∈ Ico a b, E t < y) ∧
      (∀ t ∈ Icc a b, 0 < deriv E t) ∧ (∀ t ∈ Ioc a b, E a < E t) ∧ |s b-s a| ≤ r := by
  obtain ⟨c,hc,hc'⟩ := h.fast_overshoot hf ha hw hg
  obtain ⟨b,hb,he,hl,_⟩ := h.first_gate ha hc.1 hy hc'.le
  have h₁ := hb.2.trans hc.2
  have ht := h.fast_increasing hf ha ⟨hb.1.le,h₁⟩ (y := y) (by
    intro t ht
    rcases ht.2.eq_or_lt with e|e
    · rw [e,he]
    exact (hl _ ⟨ht.1,e⟩).le) hg
  exact ⟨b,⟨hb.1,h₁⟩,he,hl,fun t htt =>
    lt_of_lt_of_le (div_pos hf.pos (mul_pos (by norm_num) h.relax)) (ht.1 t htt),ht.2,
      h.short_change hf ha ⟨hb.1.le,h₁⟩⟩

end LegLaws
end PeriodicFronts
