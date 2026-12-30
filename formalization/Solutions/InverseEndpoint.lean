module
public import Solutions.InverseEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The open end of the inverse interval

Finite physical mass implies that (1-y)Q(t,y) tends to zero at y = 1.
The primitive remains finite there even when the slope is unbounded.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η a t : ℝ} {Y : ℝ → X d} {n : ST}

theorem integrate_level_deriv {g f : ℝ → ℝ} (ha : a ∈ levels)
    (hd : ∀ y ∈ Ico a 1, HasDerivAt g (f y) y)
    (hf : ∀ y ∈ Ico a 1, 0 ≤ f y) (hl : Tendsto g (𝓝[<] 1) (𝓝 0)) :
    IntegrableOn f (Ico a 1) ∧ (∫ y in Ico a 1, f y) = -g a := by
  let G := Function.update g 1 0
  have he (y : ℝ) (hy : y < 1) : G =ᶠ[𝓝 y] g := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact Function.update_of_ne (ne_of_lt hz) _ _
  have hd' (y : ℝ) (hy : y ∈ Ico a 1) : HasDerivAt G (f y) y :=
    (hd y hy).congr_of_eventuallyEq (he y hy.2)
  have hc : ContinuousOn G (Icc a 1) := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl|h
    · apply ContinuousWithinAt.mono _ (Icc_subset_Iic_self (a := a))
      rw [← insert_Iio,continuousWithinAt_insert_self]
      change Tendsto G (𝓝[<] 1) (𝓝 (Function.update g 1 0 1))
      rw [Function.update_self]
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (Function.update_of_ne (ne_of_lt hz) _ _).symm
    exact (hd' _ ⟨hy.1,h⟩).continuousAt.continuousWithinAt
  have h₁ := fun y (hy : y ∈ Ioo a 1) => hd' y (Ioo_subset_Ico_self hy)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc h₁
    (fun y hy => hf _ (Ioo_subset_Ico_self hy))
  refine ⟨by rwa [integrableOn_Ico_iff_integrableOn_Ioo,← integrableOn_Ioc_iff_integrableOn_Ioo],?_⟩
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ha.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hc h₁
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr hi), (he a ha.2).eq_of_nhds]
  simp [G]

theorem centre_to_left {Q : ℝ → ℝ} (h : Tendsto Q (𝓝[<] 1) atTop) (d : ℝ) :
    Tendsto (fun y => d - Q y) (𝓝[<] 1) atBot := by
  refine tendsto_atBot.mpr fun a => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (d-a))] with y hy
  exact sub_le_comm.mp hy

namespace FullProfile

theorem quantile_top (h : FullProfile ε Y n) (t : ℝ) :
    Tendsto (quantile d n t) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [Ioo_mem_nhdsLT (h.level_mem t x).2] with y hy
  refine (h.level_inc t).le_iff_le.mp ?_
  rw [h.level_quantile t ⟨(h.level_mem t x).1.trans hy.1,hy.2⟩]
  exact hy.1.le

theorem anchor_left (h : FullProfile ε Y n) (t : ℝ) :
    Tendsto (anchored (n t)) atBot (𝓝 (-(sensor Y t / 4))) := by
  have he := h.version t
  have hi := (observe_integrable _).congr (ae_restrict_of_ae he.symm)
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hi
  rw [sensor,observe,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),
    ← integral_congr_ae (ae_restrict_of_ae he), Measure.restrict_congr_set Iio_ae_eq_Iic]
  refine (intervalIntegral_tendsto_integral_Iic _ hi tendsto_id).neg.congr'
    (Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_symm x 0).symm

theorem quantile_boundary (h : FullProfile ε Y n) (t : ℝ) :
    Tendsto (fun y => (1-y) * quantile d n t y) (𝓝[<] 1) (𝓝 0) := by
  let q := quantile d n t
  have ha := centre_to_left (h.quantile_top t) d
  have hb := centre_to_left ((h.quantile_top t).atTop_div_const (by norm_num : (0:ℝ) < 2)) d
  have hl := (((h.anchor_left t).comp hb).sub ((h.anchor_left t).comp ha)).const_mul 4
  rw [sub_self,mul_zero] at hl
  have hh : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ levels ∧ 0 < q y :=
    (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ioo 0 1)
      fun _ hy => Ioo_subset_Ico_self hy).and ((h.quantile_top t).eventually (eventually_gt_atTop 0))
  refine squeeze_zero' (hh.mono fun y hy => mul_nonneg (sub_nonneg.mpr hy.1.2.le) hy.2.le) ?_ hl
  filter_upwards [hh] with y hy
  have he : 2*n t (d-q y) = 1-y := by
    have hh : 2*n t (d+q y) - 1 = y := h.level_quantile t (levels_open hy.1)
    rw [h.symm]
    linarith only [hh]
  have hd := anchored_deriv (h.space t).continuous
  have hx : d-q y < d-q y/2 := by linarith [hy.2]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (anchored (n t)) (n t) hx
    (fun _ _ => (hd _).continuousAt.continuousWithinAt) (fun _ _ => hd _)
  have hi := (le_div_iff₀ (sub_pos.mpr hx)).mp (((h.inc t) hz.1).le.trans hz'.le)
  change (1-y)*q y ≤ 4*(anchored (n t) (d-q y/2)-anchored (n t) (d-q y))
  rw [← he]
  linarith only [hi]

end FullProfile
end PeriodicFronts
