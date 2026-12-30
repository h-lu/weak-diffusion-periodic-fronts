module
public import Solutions.MixCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# First comparison across cuts using compactness of positive superlevel sets
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {E : Type*} [TopologicalSpace E] {S : Set E} {V : ℝ → E → ℝ}

def Captured (l r : ℝ) (S : Set E) (V : ℝ → E → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ H : Set E, IsCompact H ∧ H ⊆ S ∧
    ∀ t ∈ Icc l r, ∀ x ∈ S, η ≤ V t x → x ∈ H

theorem section_time (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S))
    {x : E} (hx : x ∈ S) : ContinuousOn (fun u => V u x) (Icc l r) :=
  hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hx⟩)

theorem strip_contact (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S))
    (hu : Captured l r S V) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (hst : s < t) (h₀ : ∀ x ∈ S, V s x ≤ 0) {y : E} (hy : y ∈ S) (hp : 0 < V t y) :
    ∃ u ∈ Ioo s t, ∃ x ∈ S, 0 < V u x ∧
      (∀ z ∈ S, V u z ≤ V u x) ∧ (∀ v ∈ Icc s u, V v x ≤ V u x) := by
  obtain ⟨b,hb,hp'⟩ := positive_before hs.1 hst ht.2 (section_time hc hy) hp
  obtain ⟨H,hH,hI,he⟩ := hu _ hp'
  have hi : Icc s b ⊆ Icc l r := Icc_subset_Icc hs.1 (hb.2.le.trans ht.2)
  have hb' := right_mem_Icc.mpr hb.1.le
  have hm : (b,y) ∈ Icc s b ×ˢ H := ⟨hb',he b (hi hb') y hy le_rfl⟩
  obtain ⟨⟨u,x⟩,⟨hu,hx⟩,hmax⟩ :=
    (isCompact_Icc.prod hH).exists_isMaxOn ⟨_,hm⟩ (hc.mono (prod_mono hi hI))
  have h₁ : V b y ≤ V u x := hmax hm
  have h₂ := hp'.trans_le h₁
  have hl : s < u := hu.1.lt_of_ne (by rintro rfl; exact h₂.not_ge (h₀ _ (hI hx)))
  refine ⟨u,⟨hl,hu.2.trans_lt hb.2⟩,x,hI hx,h₂,?_,?_⟩
  · intro z hz
    rcases le_total (V u z) (V b y) with h|h
    · exact h.trans h₁
    exact hmax (show (u,z) ∈ Icc s b ×ˢ H from ⟨hu,he u (hi hu) z hz h⟩)
  intro v hv
  exact hmax (show (v,x) ∈ Icc s b ×ˢ H from ⟨Icc_subset_Icc_right hu.2 hv,hx⟩)

theorem max_comparison (hc : ContinuousOn (Function.uncurry V) (Icc l r ×ˢ S))
    (hu : Captured l r S V) (h₀ : ∀ x ∈ S, V l x ≤ 0)
    (hd : ∀ t ∈ times l r cuts, ∀ x ∈ S, 0 < V t x → (∀ z ∈ S, V t z ≤ V t x) →
      ∀ s < t, (∀ u ∈ Icc s t, V u x ≤ V t x) → False) :
    ∀ t ∈ Icc l r, ∀ x ∈ S, V t x ≤ 0 := by
  intro t ht
  refine propagate_to (cuts := cuts) (fun u => ∀ x ∈ S, V u x ≤ 0) ht h₀ ?_
  intro a ha b hb hab hi h y hy
  by_contra! hp
  obtain ⟨u,hu,x,hx,h₁,h₂,h₃⟩ := strip_contact hc hu ha hb hab h hy hp
  exact hd u (hi hu) x hx h₁ h₂ a hu.1 h₃

end Mix

end PeriodicFronts
