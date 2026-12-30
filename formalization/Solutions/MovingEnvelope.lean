module
public import Solutions.MovingObservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating an envelope along a moving maximizer
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem secant {F D : ℝ → ℝ} (h : ∀ u ∈ uIcc a b, HasDerivAt F (D u) u) :
    ∃ u ∈ uIcc a b, F b - F a = (b-a) * D u := by
  rcases lt_trichotomy a b with hlt|rfl|hgt
  · rw [uIcc_of_le hlt.le] at h ⊢
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F D hlt
      (fun u hu => (h _ hu).continuousAt.continuousWithinAt)
      (fun u hu => h _ (Ioo_subset_Icc_self hu))
    exact ⟨u,Ioo_subset_Icc_self hu,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩
  · exact ⟨a,left_mem_uIcc,by ring⟩
  rw [uIcc_of_ge hgt.le] at h ⊢
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F D hgt
    (fun u hu => (h _ hu).continuousAt.continuousWithinAt)
    (fun u hu => h _ (Ioo_subset_Icc_self hu))
  refine ⟨u,Ioo_subset_Icc_self hu,?_⟩
  rw [he,show b-a = -(a-b) by ring,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
  ring

theorem middle {Z C : ℝ → ℝ} (hz : Continuous Z)
    (hc : ∀ u, C u ∈ uIcc (Z t) (Z u)) : Tendsto C (𝓝 t) (𝓝 (Z t)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun u =>
      Real.dist_le_of_mem_uIcc (hc u) left_mem_uIcc) ?_)
  simpa using (tendsto_const_nhds (x := Z t)).dist (hz.tendsto t)

variable {F D : ST} {Z R : ℝ → ℝ} {S : Set ℝ}

/-- The same one-dimensional mean value theorem works for moving parameters
even when the set of allowed parameters has a boundary. -/
theorem partial_slope (hd : ∀ t, ∀ y ∈ S, HasDerivAt (fun u => F u y) (D t y) t)
    (hc : ContinuousOn (Function.uncurry D) (plane S)) (hz : Continuous Z)
    (hm : ∀ u, Z u ∈ S) (t : ℝ) :
    Tendsto (fun u => (F u (Z u) - F t (Z u))/(u-t)) (𝓝[≠] t) (𝓝 (D t (Z t))) := by
  choose C hC he using fun u => secant (a := t) (b := u)
    (fun v _ => hd v (Z u) (hm u))
  have ht := middle (Z := id) continuous_id hC
  have hv := (hc (t,Z t) ⟨mem_univ _,hm t⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds (hz.tendsto t),
      Eventually.of_forall fun u => ⟨mem_univ _,hm u⟩⟩)
  refine (hv.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change D (C u) (Z u) = _
  rw [he,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu)]

theorem envelope (hd : ∀ t, ∀ y ∈ S, HasDerivAt (fun u => F u y) (D t y) t)
    (hc : ContinuousOn (Function.uncurry D) (plane S)) (hz : Continuous Z)
    (hm : ∀ u, Z u ∈ S)
    (hr : ∀ t u, R u - R t ≤ F u (Z t) - F t (Z t)) (t : ℝ) :
    HasDerivAt R (D t (Z t)) t := by
  have h₁ := partial_slope hd hc hz hm t
  have h₂ := hasDerivAt_iff_tendsto_slope.mp (hd t (Z t) (hm t))
  have h₃ := h₁.min h₂
  have h₄ := h₁.max h₂
  rw [min_self] at h₃
  rw [max_self] at h₄
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₄ (Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun u => ?_)
  · rw [slope_def_field,slope_def_field]
    rcases le_total t u with h|h
    · exact min_le_of_left_le (div_le_div_of_nonneg_right
        (by linarith only [hr u t]) (sub_nonneg.mpr h))
    exact min_le_of_right_le (div_le_div_of_nonpos_of_le (sub_nonpos.mpr h) (hr t u))
  rw [slope_def_field,slope_def_field]
  rcases le_total t u with h|h
  · exact le_max_of_le_right (div_le_div_of_nonneg_right (hr t u) (sub_nonneg.mpr h))
  exact le_max_of_le_left (div_le_div_of_nonpos_of_le (sub_nonpos.mpr h)
    (by linarith only [hr u t]))

end Moving

end PeriodicFronts
