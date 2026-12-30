module
public import Solutions.CompressedSet
import Mathlib.Tactic.Linarith

/-!
# First hits and transverse crossings of real sections
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter
open scoped Topology
set_option autoImplicit false
variable {f : ℝ → ℝ} {a b c v : ℝ}

theorem first_up (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (ha : f a < c) (hb : c ≤ f b) :
    ∃ t ∈ Ioc a b, f t = c ∧ (∀ s ∈ Ico a t, f s < c) ∧
      ∀ v : ℝ, HasDerivAt f v t → 0 ≤ v := by
  have hk : IsCompact (Icc a b ∩ f ⁻¹' Ici c) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t,⟨⟨ht,ht'⟩,hv⟩,hm⟩ := hk.exists_isLeast ⟨b,right_mem_Icc.mpr hab,hb⟩
  have hv' : c ≤ f t := hv
  have ht₀ := ht.lt_of_ne (by rintro rfl; exact ha.not_ge hv')
  have he (s : ℝ) (hs : s ∈ Ico a t) : f s < c :=
    lt_of_not_ge fun h => hs.2.not_ge (hm ⟨⟨hs.1,hs.2.le.trans ht'⟩,h⟩)
  have eq : f t = c := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht (hc.mono (Icc_subset_Icc_right ht'))
      ⟨ha.le,hv'⟩
    rcases hs.2.eq_or_lt with h|h
    · rwa [← h]
    exact False.elim ((he s ⟨hs.1,h⟩).ne hs')
  refine ⟨t,⟨ht₀,ht'⟩,eq,he,fun v hd => deriv_left_sign ht₀ hd.hasDerivWithinAt ?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with h|h
  · exact le_of_eq (congrArg f h)
  exact (he s ⟨hs.1,h⟩).le.trans hv'

theorem first_down (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (ha : c < f a) (hb : f b ≤ c) :
    ∃ t ∈ Ioc a b, f t = c ∧ (∀ s ∈ Ico a t, c < f s) ∧
      ∀ v : ℝ, HasDerivAt f v t → v ≤ 0 := by
  obtain ⟨t,ht,he,h₁,h₂⟩ := first_up hc.neg hab (neg_lt_neg ha) (neg_le_neg hb)
  exact ⟨t,ht,neg_injective he,fun s hs => neg_lt_neg_iff.mp (h₁ _ hs),
    fun _ hd => neg_nonneg.mp (h₂ _ hd.neg)⟩

theorem derivative_negative_right (hd : HasDerivAt f v a) (hv : v < 0) :
    ∀ᶠ t in 𝓝[>] a, f t < f a := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp
    (hd.hasDerivWithinAt (s := Ioi a))
  filter_upwards [h.eventually_lt_const hv,self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field] at ht
  rw [div_lt_iff₀ (sub_pos.mpr ha),zero_mul,sub_neg] at ht
  exact ht

theorem derivative_negative_left (hd : HasDerivAt f v a) (hv : v < 0) :
    ∀ᶠ t in 𝓝[<] a, f a < f t := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp
    (hd.hasDerivWithinAt (s := Iio a))
  filter_upwards [h.eventually_lt_const hv,self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field] at ht
  rw [div_lt_iff_of_neg (sub_neg.mpr ha),zero_mul,sub_pos] at ht
  exact ht

theorem below_barrier (hc : ContinuousOn f (Icc a b)) (hab : a < b)
    (ha : f a ≤ c) (hd : ∀ r ∈ Icc a b, f r = c → ∃ v : ℝ, HasDerivAt f v r ∧ v < 0) :
    f b < c := by
  obtain ⟨s,hs,he⟩ : ∃ s ∈ Ico a b, f s < c := by
    rcases ha.eq_or_lt with h|h
    · obtain ⟨v,hv,hv'⟩ := hd a (left_mem_Icc.mpr hab.le) h
      obtain ⟨s,hs,he⟩ := ((derivative_negative_right hv hv').and (Ioo_mem_nhdsGT hab)).exists
      exact ⟨s,Ioo_subset_Ico_self he,hs.trans_eq h⟩
    exact ⟨a,⟨le_rfl,hab⟩,h⟩
  by_contra! h
  obtain ⟨t,ht,he,_,ht'⟩ := first_up (hc.mono (Icc_subset_Icc_left hs.1)) hs.2.le he h
  obtain ⟨v,hv,hv'⟩ := hd t ⟨hs.1.trans ht.1.le,ht.2⟩ he
  exact hv'.not_ge (ht' v hv)

theorem above_barrier (hc : ContinuousOn f (Icc a b)) (hab : a < b)
    (ha : c ≤ f a) (hd : ∀ r ∈ Icc a b, f r = c → ∃ v : ℝ, HasDerivAt f v r ∧ 0 < v) :
    c < f b := by
  apply neg_lt_neg_iff.mp
  refine below_barrier (f := -f) (a := a) (b := b) hc.neg hab (neg_le_neg ha) ?_
  intro r hr he
  obtain ⟨v,hv,hv'⟩ := hd r hr (neg_injective he)
  exact ⟨_,hv.neg,neg_neg_of_pos hv'⟩

end PeriodicFronts
