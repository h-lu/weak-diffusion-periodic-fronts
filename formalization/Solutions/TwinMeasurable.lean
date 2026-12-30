module
public import Solutions.TwinSpaceTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Measurability of weighted sizes on the smooth pieces
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

variable {S : Set ℝ} {U : ST} {α : ℝ} {cuts : Finset ℝ}

theorem sup_meas (hs : MeasurableSet S)
    (hu : ContinuousOn (Function.uncurry U) (S ×ˢ openLevels))
    (hf : ∀ t ∈ S, SizeFinite α (U t)) :
    AEStronglyMeasurable (fun t => sSup (levelSup α (U t) '' levels)) (volume.restrict S) := by
  let F := fun t : S => sSup (levelSup α (U t) '' levels)
  have hl : LowerSemicontinuous F := by
    intro t a ha
    obtain ⟨_,⟨x,hx,rfl⟩,hh⟩ := exists_lt_of_lt_csSup
      (show (levelSup α (U t) '' levels).Nonempty from ⟨_,mem_image_of_mem _ zero_level⟩) ha
    have hc : Continuous (fun s : S => U s x) :=
      hu.comp_continuous (f := fun s : S => ((s:ℝ),x))
        (continuous_subtype_val.prodMk continuous_const) (fun s => ⟨s.property,levels_open hx⟩)
    have hv : Continuous (fun s : S => levelSup α (U s) x) :=
      continuous_const.mul (continuous_const.mul hc).abs
    filter_upwards [hv.continuousAt.eventually_const_lt hh] with s hs
    exact hs.trans_le (le_csSup (hf _ s.property).2 (mem_image_of_mem _ hx))
  apply AEMeasurable.aestronglyMeasurable
  rw [aemeasurable_restrict_iff_comap_subtype hs]
  exact hl.measurable.aemeasurable

theorem size_meas (hs : MeasurableSet S) (ha : 0 ≤ α)
    (hu : ContinuousOn (Function.uncurry U) (S ×ˢ openLevels))
    (hf : ∀ t ∈ S, SizeFinite α (U t)) :
    AEStronglyMeasurable (fun t => levelSize α (U t)) (volume.restrict S) := by
  let J := fun z : ℝ × ℝ => (1-z.2)^α * |U z.1 z.2|
  have hc : ContinuousOn J (S ×ˢ levels) :=
    ((continuousOn_const.sub continuous_snd.continuousOn).rpow_const
      (fun _ _ => Or.inr ha)).mul ((hu.mono (Set.prod_mono Subset.rfl levels_open)).abs)
  have hm : AEStronglyMeasurable J ((volume.restrict S).prod (volume.restrict levels)) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (hs.prod measurableSet_Ico)
  exact hm.integral_prod_right'.add (sup_meas hs hu hf)

theorem times_ae (l r : ℝ) (cuts : Finset ℝ) : Mix.times l r cuts =ᵐ[volume] Icc l r :=
  (sdiff_null_ae_eq_self (cuts.finite_toSet.measure_zero volume)).trans Ioo_ae_eq_Icc

theorem size_integrable (ha : 0 ≤ α)
    (hu : ContinuousOn (Function.uncurry U) (Mix.times l r cuts ×ˢ openLevels))
    (hf : ∀ t ∈ Icc l r, SizeFinite α (U t)) (hb : ∀ t ∈ Icc l r, levelSize α (U t) ≤ M) :
    IntegrableOn (fun t => levelSize α (U t)) (Icc l r) := by
  have hm := size_meas (Mix.times_open l r cuts).measurableSet ha hu
    (fun t ht => hf t (Ioo_subset_Icc_self ht.1))
  rw [Measure.restrict_congr_set (times_ae l r cuts)] at hm
  refine (integrableOn_const (C := M) (s := Icc l r) (μ := volume)
    (isCompact_Icc.measure_lt_top.ne)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (Mix.size_nonneg (hf t ht))]
  exact hb t ht

end Twin

end PeriodicFronts
