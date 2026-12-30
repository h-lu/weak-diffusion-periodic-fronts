module
public import Solutions.CubicLogEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The full logarithmic velocity moment for every physical speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

namespace Cut
variable (h : Cut w c)
include h

theorem rate_integrable : IntervalIntegrable (cumulativeRate w) volume 0 c := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := cumulative w)
  · rw [uIcc_of_le h.mem.1]
    exact h.cumulative_cont
  · rw [min_eq_left h.mem.1,max_eq_right h.mem.1]
    exact fun _ ht => h.deriv_cumulative ht
  · rw [min_eq_left h.mem.1,max_eq_right h.mem.1]
    exact fun _ ht => h.rate_nn ht

/-- The integral is controlled by a continuous primitive even though the weight
diverges. The positive-time interval past the minimum has zero integrand. -/
theorem weighted {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t ∈ Ioo 0 c, 0 ≤ f t ∧ f t ≤ logWeight t) :
    IntervalIntegrable (fun t => f t * nMinus w t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f t * nMinus w t) ≤ 255/1000 := by
  have hh := h.rate_integrable
  have ha : ∀ t ∈ Ioo 0 c, f t * nMinus w t ≤ cumulativeRate w t :=
    fun t ht => (mul_le_mul_of_nonneg_right (hb t ht).2 (nMinus_nonneg w t)).trans
      (h.weight_le ht)
  have hi : IntervalIntegrable (fun t => f t * nMinus w t) volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.mem.1] at hh ⊢
    have hm' := (minus_int h.speed).mono_set (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl h.mem.2))
    refine Integrable.mono' hh (hm.aestronglyMeasurable.mul hm'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hb t ht).1 (nMinus_nonneg w t))]
    exact ha t ht
  have hj : IntervalIntegrable (fun t => f t * nMinus w t) volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.mem.2]
    refine (integrable_zero ℝ ℝ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [h.minus_after ht,mul_zero,Pi.zero_apply]
  refine ⟨hi.trans hj,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
    h.minus_tail le_rfl le_rfl h.mem.2 f,add_zero]
  refine (intervalIntegral.integral_mono_on_of_le_Ioo h.mem.1 hi hh ha).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.mem.1
    h.cumulative_cont (fun _ ht => h.deriv_cumulative ht) hh,cumulative_zero,sub_zero]
  exact h.cumulative_bound

end Cut

theorem log_moment (hw : Speed w) :
    IntervalIntegrable (fun t => logWeight t * nMinus w t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, logWeight t * nMinus w t) ≤ 255/1000 := by
  obtain ⟨c,h⟩ := exists_cut hw
  exact h.weighted (by unfold logWeight; fun_prop) (fun _ ht =>
    ⟨logWeight_nn ⟨ht.1,ht.2.trans h.in_unit.2⟩,le_rfl⟩)

/-- The inverse hyperbolic sine moment in the dissipation speed bounds of §6. -/
theorem arsinh_moment (hw : Speed w) :
    IntervalIntegrable (fun t => arsinh ((90/100)/t) / 2 * nMinus w t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, arsinh ((90/100)/t) / 2 * nMinus w t) ≤ 255/1000 := by
  obtain ⟨c,h⟩ := exists_cut hw
  refine h.weighted ((Real.continuous_arsinh.measurable.comp
    (measurable_const.div measurable_id')).div_const 2) ?_
  intro t ht
  have := ht.1
  exact ⟨div_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity)) (by norm_num),
    arsinh_le_log ⟨ht.1,ht.2.le.trans h.loc.2⟩⟩

/-- Uniform cumulative variation up to every observation, including after the minimum. -/
theorem minus_root (hw : Speed w) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..t, nMinus w u) ≤ 37/100*√t := by
  obtain ⟨c,h⟩ := exists_cut hw
  have hu : min t c ∈ Icc (0:ℝ) 1 :=
    ⟨le_min ht.1 h.mem.1,(min_le_left _ _).trans ht.2⟩
  rw [h.cum_minus ht]
  refine (decrement_le hw hu).trans ?_
  have hv := bend_nn (min t c)
  have ha := div_le_self hv (le_add_of_nonneg_right hv)
  have hr := Real.sqrt_le_sqrt (min_le_left t c)
  unfold envelope
  unfold bend at ha ⊢
  linarith only [ha,hu.1,hr,Real.sqrt_nonneg t]

end Cubic

end PeriodicFronts
