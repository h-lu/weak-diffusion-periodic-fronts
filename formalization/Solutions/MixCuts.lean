module
public import Solutions.MixRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Propagation through arbitrary finite exceptional sets without iteration losses
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem propagate (P : ℝ → Prop) (hc : Finset ℝ) (hl : l ≤ r) (h₀ : P l)
    (hs : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a < b → (∀ t ∈ Ioo a b, t ∉ hc) → P a → P b) :
    P r := by
  induction hc using Finset.induction_on generalizing l r with
  | empty =>
    rcases hl.eq_or_lt with h|h
    · rwa [← h]
    exact hs _ (left_mem_Icc.mpr hl) _ (right_mem_Icc.mpr hl) h (by simp) h₀
  | @insert c d _ ih =>
    by_cases hi : c ∈ Ioo l r
    · have hh : c ∈ Icc l r := Ioo_subset_Icc_self hi
      have hu : P c := by
        refine ih hi.1.le h₀ ?_
        intro a ha b hb hab hd
        refine hs a (Icc_subset_Icc_right hh.2 ha) b (Icc_subset_Icc_right hh.2 hb) hab ?_
        intro s h
        exact (not_congr Finset.mem_insert).mpr <| not_or.mpr ⟨(h.2.trans_le hb.2).ne,hd s h⟩
      refine ih hh.2 hu ?_
      intro a ha b hb hab hd
      refine hs a (Icc_subset_Icc_left hh.1 ha) b (Icc_subset_Icc_left hh.1 hb) hab ?_
      intro s h
      exact (not_congr Finset.mem_insert).mpr <| not_or.mpr ⟨(ha.1.trans_lt h.1).ne',hd s h⟩
    refine ih hl h₀ ?_
    intro a ha b hb hab hd
    refine hs a ha b hb hab ?_
    intro s h
    have h₁ : s ∈ Ioo l r := ⟨ha.1.trans_lt h.1,h.2.trans_le hb.2⟩
    exact (not_congr Finset.mem_insert).mpr <| not_or.mpr ⟨ne_of_mem_of_not_mem h₁ hi,hd s h⟩

theorem propagate_to (P : ℝ → Prop) (ht : t ∈ Icc l r) (h₀ : P l)
    (hs : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a < b → Ioo a b ⊆ times l r cuts → P a → P b) :
    P t := by
  apply propagate P cuts ht.1 h₀
  intro a ha b hb hab hd
  have hu : Icc l t ⊆ Icc l r := Icc_subset_Icc_right ht.2
  exact hs a (hu ha) b (hu hb) hab fun s h =>
    ⟨⟨ha.1.trans_lt h.1,h.2.trans_le (hb.2.trans ht.2)⟩,hd s h⟩

theorem positive_before (ha : l ≤ s) (hb : s < t) (hc : t ≤ r) (hf : ContinuousOn f (Icc l r))
    (hp : 0 < f t) : ∃ u ∈ Ioo s t, 0 < f u := by
  have hu : Icc s t ⊆ Icc l r := Icc_subset_Icc ha hc
  have h := (hf.mono hu) t (right_mem_Icc.mpr hb.le)
  have he : Tendsto f (𝓝[<] t) (𝓝 (f t)) :=
    h.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hb))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hb)).and (he.eventually_const_lt hp)).exists

end Mix

end PeriodicFronts
