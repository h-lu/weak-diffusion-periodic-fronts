module
public import Solutions.PassDrivers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison with a barrier for clocks differentiable only in the interior
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

/-- The last point below the threshold removes the need for differentiability
at either endpoint or strict separation at the initial time. -/
theorem stay_le (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ c)
    (hd : ∀ t ∈ Ioo a b, c < f t → ∃ v, HasDerivAt f v t ∧ v ≤ 0) : f b ≤ c := by
  by_contra! hb
  have hs : IsCompact (Icc a b ∩ f ⁻¹' Iic c) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,⟨h₁,h₂⟩,h₃⟩ := hs.exists_isGreatest ⟨a,left_mem_Icc.mpr hab,ha⟩
  change f s ≤ c at h₂
  have hsb := h₁.2.lt_of_ne (by rintro rfl; exact hb.not_ge h₂)
  have he : f b-f s ≤ 0*(b-s) := by
    apply rate_upper hsb (hc.mono (Icc_subset_Icc_left h₁.1))
    intro t ht
    have hi := h₁.1.trans_lt ht.1
    exact hd t ⟨hi,ht.2⟩ (lt_of_not_ge fun h =>
      ht.1.not_ge (h₃ ⟨⟨hi.le,ht.2.le⟩,h⟩))
  linarith only [he,h₂,hb]

theorem stay_ge (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : c ≤ f a)
    (hd : ∀ t ∈ Ioo a b, f t < c → ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : c ≤ f b := by
  apply neg_le_neg_iff.mp
  refine stay_le (f := -f) hab hc.neg (neg_le_neg ha) ?_
  intro t ht he
  obtain ⟨v,hv,hl⟩ := hd t ht (neg_lt_neg_iff.mp he)
  exact ⟨-v,hv.neg,neg_nonpos.mpr hl⟩

theorem under (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a ≤ g a) (hd : ∀ t ∈ Ioo a b, g t < f t →
      ∃ v w, HasDerivAt f v t ∧ HasDerivAt g w t ∧ v ≤ w) : f b ≤ g b := by
  apply sub_nonpos.mp
  refine stay_le (f := f-g) hab (hf.sub hg) (sub_nonpos.mpr ha) ?_
  intro t ht he
  obtain ⟨v,w,hv,hw,hl⟩ := hd t ht (sub_pos.mp he)
  exact ⟨_,hv.sub hw,sub_nonpos.mpr hl⟩

theorem stay_abs (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : |f a| ≤ c)
    (hd : ∀ t ∈ Ioo a b, c < |f t| → ∃ v, HasDerivAt f v t ∧ f t*v ≤ 0) : |f b| ≤ c := by
  have hp := (abs_nonneg _).trans ha
  rw [abs_le] at ha ⊢
  constructor
  · apply stay_ge hab hc ha.1
    intro t ht he
    have hn := he.trans_le (neg_nonpos.mpr hp)
    obtain ⟨v,hv,hl⟩ := hd t ht (by rw [abs_of_neg hn]; linarith only [he])
    exact ⟨_,hv,nonneg_of_mul_nonpos_right hl hn⟩
  apply stay_le hab hc ha.2
  intro t ht he
  have hn := hp.trans_lt he
  obtain ⟨v,hv,hl⟩ := hd t ht (by rw [abs_of_pos hn]; exact he)
  exact ⟨_,hv,nonpos_of_mul_nonpos_right hl hn⟩

theorem rate_min (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ m ≤ v) :
    m*(b-a) ≤ f b-f a := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  exact rate_lower hlt hc hd

theorem rate_max (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ v ≤ M) :
    f b-f a ≤ M*(b-a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  exact rate_upper hlt hc hd

end Passage

end PeriodicFronts
