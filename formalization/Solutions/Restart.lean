module
public import Solutions.HeatSemigroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restarting the coupled integral equation

The semigroup formulas allow splitting off the old history even though
the flux only has L¹ regularity in space.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {ε η s t T : ℝ} {Q : ℝ → Ambient} {q : Ambient}

theorem split_history {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hs : 0 ≤ s) (ht : 0 ≤ t) (hi : IntegrableOn f (Ioo 0 (s+t))) :
    (∫ r in Ioo 0 (s+t), f r) = (∫ r in Ioo 0 s, f r) + ∫ r in Ioo 0 t, f (s+r) := by
  have hu := add_nonneg hs ht
  have hv := le_add_of_nonneg_right (a := s) ht
  have h₁ : IntervalIntegrable f volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mpr (hi.mono_set (Ioo_subset_Ioo_right hv))
  have h₂ : IntervalIntegrable f volume s (s+t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hv).mpr (hi.mono_set (Ioo_subset_Ioo_left hs))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu,
    ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_add_left f, add_zero,
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

theorem sourceL_split (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 < t)
    (hc : ContinuousOn Q (Icc 0 (s+t))) :
    sourceL ε (s+t) Q = convL (heatL ε t) (sourceL ε s Q) +
      sourceL ε t (fun r => Q (s+r)) := by
  have hQ := hc.mono (Icc_subset_Icc_right (le_add_of_nonneg_right ht.le))
  unfold sourceL
  rw [split_history hs ht.le (heatForcing_integrable hε (add_nonneg hs ht.le) hc),
    ← convMap_apply, ← (convMap _).integral_comp_comm (heatForcing_integrable hε hs hQ)]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [convMap_apply, heatForcing_add hε ht (sub_pos.mpr hr.2), show s+t-r = t+(s-r) by ring]
  · simp only [add_sub_add_left_eq_sub]

theorem initialL_split (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 < t) (q : Ambient) :
    initialL ε (s+t) q = convL (heatL ε t) (freeL ε s q) := by
  rcases hs.eq_or_lt with hs|hs
  · simp [← hs, freeL, initialL]
  rw [freeL, ite_eq_right hs.ne', initialL, initialL, ← convL_assoc, heatL_add hε ht hs,
    add_comm t s]

theorem restart_density (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 < t)
    (hc : ContinuousOn Q (Icc 0 (s+t)))
    (h₁ : (Q s).fst - refExcess = freeL ε s q + sourceL ε s Q)
    (h₂ : (Q (s+t)).fst - refExcess = initialL ε (s+t) q + sourceL ε (s+t) Q) :
    (Q (s+t)).fst - refExcess = initialL ε t (Q s) + sourceL ε t (fun r => Q (s+r)) := by
  rw [h₂, sourceL_split hε hs ht hc, initialL_split hε hs ht, initialL, h₁, convL_add,
    add_assoc]

theorem OnSegment.free_density (h : OnSegment ε η q Q T) (hs : s ∈ Icc 0 T) :
    (Q s).fst - refExcess = freeL ε s q + sourceL ε s Q := by
  conv_lhs => rw [h.2 hs]
  simp only [advance, WithLp.toLp_fst, add_sub_cancel_left]

theorem OnSegment.restart (h : OnSegment ε η q Q T) (hε : 0 < ε) (hη : 0 < η)
    (hs : 0 ≤ s) (ht : s+t ≤ T) :
    OnSegment ε η (Q s) (fun r => Q (s+r)) t := by
  refine ⟨h.1.comp (continuousOn_const.add continuousOn_id)
    (fun r hr => ⟨add_nonneg hs hr.1, (add_le_add_right hr.2 _).trans ht⟩), ?_⟩
  intro a ha
  rcases ha.1.eq_or_lt with h₀|h₀
  · simp only [← h₀, advance_zero, add_zero]
  apply (law_iff_advance hη h₀).mp
  have hu : s+a ∈ Icc 0 T := ⟨add_nonneg hs h₀.le, (add_le_add_right ha.2 _).trans ht⟩
  have hv : s ∈ Icc 0 T := ⟨hs, (le_add_of_nonneg_right h₀.le).trans hu.2⟩
  have hc := (h.mono hu.2).1
  have hf := h.law hη ⟨add_pos_of_nonneg_of_pos hs h₀, hu.2⟩
  refine ⟨restart_density hε hs h₀ hc (h.free_density hv) hf.1, ?_⟩
  have h₁ : η*((Q s).snd-q.snd) = ∫ r in Ioo 0 s, drive (Q r) := by
    rcases hs.eq_or_lt with hs|hs
    · simp [← hs, h.zero (hv.1.trans hv.2)]
    exact (h.law hη ⟨hs,hv.2⟩).2
  have h₂ := hf.2
  rw [split_history hs h₀.le (drive_int hc)] at h₂
  dsimp only
  linarith

theorem ambientFlow_add (hε : 0 < ε) (hη : 0 < η) (q : Ambient) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ambientFlow hε hη q (s+t) = ambientFlow hε hη (ambientFlow hε hη q s) t := by
  have h := (ambientFlow_segment hε hη q (add_nonneg hs ht)).restart hε hη hs le_rfl
  exact h.unique hε hη (ambientFlow_segment hε hη _ ht) (right_mem_Icc.mpr ht)

end PeriodicFronts
