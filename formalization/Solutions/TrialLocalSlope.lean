module
public import Solutions.TrialOptRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Slopes with a moving parameter on an open interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem squeeze_deriv {F L U : ℝ → ℝ}
    (hb : ∀ᶠ u in 𝓝[≠] t, F u - F t ∈ Icc (L u) (U u))
    (hl : Tendsto (fun u => L u/(u-t)) (𝓝[≠] t) (𝓝 a))
    (hu : Tendsto (fun u => U u/(u-t)) (𝓝[≠] t) (𝓝 a)) :
    HasDerivAt F a t := by
  have h₁ := hl.min hu
  have h₂ := hl.max hu
  rw [min_self] at h₁
  rw [max_self] at h₂
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hb] with u h
    rw [slope_def_field]
    rcases le_total t u with he|he
    · exact min_le_of_left_le (div_le_div_of_nonneg_right h.1 (sub_nonneg.mpr he))
    exact min_le_of_right_le (div_le_div_of_nonpos_of_le (sub_nonpos.mpr he) h.2)
  filter_upwards [hb] with u h
  rw [slope_def_field]
  rcases le_total t u with he|he
  · exact le_max_of_le_right (div_le_div_of_nonneg_right h.2 (sub_nonneg.mpr he))
  exact le_max_of_le_left (div_le_div_of_nonpos_of_le (sub_nonpos.mpr he) h.1)

theorem moving_quotient {E : Type} [TopologicalSpace E] {S : Set E} {Z : ℝ → E}
    {F D : ℝ → E → ℝ} {I : Set ℝ}
    (ht : I ∈ 𝓝 t) (hi : OrdConnected I)
    (hd : ∀ v ∈ I, ∀ z ∈ S, HasDerivAt (fun u => F u z) (D v z) v)
    (hc : ContinuousOn (Function.uncurry D) (I ×ˢ S))
    (hz : ContinuousOn Z I) (hm : MapsTo Z I S) :
    Tendsto (fun u => (F u (Z u) - F t (Z u))/(u-t)) (𝓝[≠] t) (𝓝 (D t (Z t))) := by
  have hx := mem_of_mem_nhds ht
  have he (u : ℝ) : ∃ v ∈ uIcc t u, u ∈ I → F u (Z u) - F t (Z u) = (u-t)*D v (Z u) := by
    by_cases hu : u ∈ I
    · obtain ⟨v,hv,h⟩ := Moving.secant (a := t) (b := u)
        (fun x h => hd x (hi.uIcc_subset hx hu h) _ (hm hu))
      exact ⟨v,hv,fun _ => h⟩
    exact ⟨t,left_mem_uIcc,fun h => (hu h).elim⟩
  choose C hmC hC using he
  have hv := (hc (t,Z t) ⟨hx,hm hx⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(middle (Z := id) continuous_id hmC).prodMk_nhds
      (hz.continuousAt ht).tendsto, (show ∀ᶠ u in 𝓝 t, u ∈ I from ht).mono
        (fun u hu => ⟨hi.uIcc_subset hx hu (hmC u),hm hu⟩)⟩)
  refine (hv.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with u hne hu
  change D (C u) (Z u) = _
  rw [hC u hu,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

end TrialFlow

end PeriodicFronts
