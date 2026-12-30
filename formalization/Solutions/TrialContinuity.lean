module
public import Solutions.TrialLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Parameter continuity for interior roots and integrals up to closed endpoints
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


section
variable {E : Type} [TopologicalSpace E] {S : Set E} {I : Set ℝ}
  {F : E → ℝ → ℝ} {L R : E → ℝ}

theorem section_uniform (hi : IsCompact I)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ I)) {e : E} (he : e ∈ S) :
    TendstoUniformlyOn F (F e) (𝓝[S] e) I := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hi).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  have ht := (hc (e,x) ⟨he,hx⟩).tendsto
  rw [nhdsWithin_prod_eq] at ht
  obtain ⟨A,hA,D,hD,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht _ (half_pos hε))
  have hu : ContinuousOn (F e) I :=
    hc.comp (continuous_const.prodMk continuous_id').continuousOn fun _ hh => ⟨he,hh⟩
  have hv := Metric.tendsto_nhds.mp (hu x hx) _ (half_pos hε)
  refine ⟨_,hv.and hD,?_⟩
  filter_upwards [hA] with q hq y hy
  have h₁ : dist (F q y) (F e x) < ε/2 := h hq hy.2
  rw [dist_comm] at h₁
  exact (dist_triangle _ (F e x) _).trans_lt (by linarith only [hy.1,h₁])

theorem cont_interval [FirstCountableTopology E] (ha : a ≤ b)
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ Icc a b)) :
    ContinuousOn (fun e => ∫ x in Icc a b, F e x) S := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
  intro e he
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · rw [uIcc_of_le ha]
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hc.comp (continuous_const.prodMk continuous_id').continuousOn fun _ hh => ⟨hq,hh⟩
  rw [uIcc_of_le ha]
  exact section_uniform isCompact_Icc hc he

theorem cont_root (hi : IsOpen I) (hr : ContinuousOn R S)
    (hm : ∀ e ∈ S, StrictMonoOn (F e) I)
    (hc : ∀ x ∈ I, ContinuousOn (fun e => F e x) S)
    (he : ∀ e ∈ S, L e ∈ I ∧ F e (L e) = R e) : ContinuousOn L S := by
  intro e hy
  have hv := hi.mem_nhds (he _ hy).1
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨x,⟨hx,h₁⟩,h₂⟩ := (((eventually_mem_set.mpr hv).and
      (eventually_mem_set.mpr (Ioi_mem_nhds ha))).filter_mono
        (nhdsWithin_le_nhds (s := Iio (L e))) |>.and self_mem_nhdsWithin).exists
    have ht := hm _ hy hx (he _ hy).1 h₂
    rw [(he _ hy).2] at ht
    filter_upwards [self_mem_nhdsWithin,(hc x hx e hy).tendsto.eventually_lt
      (hr e hy).tendsto ht] with u hu hh
    rw [← (he _ hu).2] at hh
    exact lt_trans h₁ (((hm _ hu).lt_iff_lt hx (he _ hu).1).mp hh)
  obtain ⟨x,⟨hx,h₁⟩,h₂⟩ := (((eventually_mem_set.mpr hv).and
    (eventually_mem_set.mpr (Iio_mem_nhds ha))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (L e))) |>.and self_mem_nhdsWithin).exists
  have ht := hm _ hy (he _ hy).1 hx h₂
  rw [(he _ hy).2] at ht
  filter_upwards [self_mem_nhdsWithin,(hr e hy).tendsto.eventually_lt
    (hc x hx e hy).tendsto ht] with u hu hh
  rw [← (he _ hu).2] at hh
  exact lt_trans (((hm _ hu).lt_iff_lt (he _ hu).1 hx).mp hh) h₁

theorem cont_anti_root (hi : IsOpen I) (hr : ContinuousOn R S)
    (hm : ∀ e ∈ S, StrictAntiOn (F e) I)
    (hc : ∀ x ∈ I, ContinuousOn (fun e => F e x) S)
    (he : ∀ e ∈ S, L e ∈ I ∧ F e (L e) = R e) : ContinuousOn L S :=
  cont_root (F := fun e x => -F e x) hi hr.neg (fun _ h => (hm _ h).neg)
    (fun x hx => (hc x hx).neg) (fun _ h => ⟨(he _ h).1,congrArg Neg.neg (he _ h).2⟩)

end

end TrialFlow

end PeriodicFronts
