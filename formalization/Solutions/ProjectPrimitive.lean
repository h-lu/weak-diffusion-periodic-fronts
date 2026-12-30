module
public import Solutions.ProjectMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!
# A sharp absolute deviation bound on each compact interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem prefix_parts {D : ℝ → ℝ} (hz : z ≤ x) (hc : ContinuousOn D (Icc z x)) :
    (∫ y in z..x, (1-y)*D y) = (1-x)*(∫ y in z..x, D y) +
      ∫ y in z..x, ∫ t in z..y, D t := by
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hz
  have hd := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y => 1-y) (u' := fun _ => -1) (v := fun y => ∫ t in z..y, D t)
    (v' := D) (a := z) (b := x) (continuous_const.sub continuous_id').continuousOn hd
    (fun y _ => (hasDerivAt_id' y).const_sub 1) ?_
    (intervalIntegrable_const) hi
  · simp only [intervalIntegral.integral_same,mul_zero,sub_zero,neg_one_mul,
      intervalIntegral.integral_neg,sub_neg_eq_add] at he
    exact he
  rw [min_eq_left hz,max_eq_right hz]
  intro y hy
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hy)
    (hc.continuousAt (Icc_mem_nhds hy.1 hy.2))

theorem prefix_deviation {P D : ℝ → ℝ} (hx : x ∈ Ico z 1)
    (hd : ∀ y ∈ Icc z x, HasDerivAt P (D y) y) (hc : ContinuousOn D (Icc z x)) :
    (∫ y in Ioc z x, |P y - P z|) ≤ ∫ y in Ioc z x, (1-y)*|D y| := by
  have hp : ContinuousOn P (Icc z x) :=
    fun _ hy => (hd _ hy).continuousAt.continuousWithinAt
  have hi := hc.abs.intervalIntegrable_of_Icc (μ := volume) hx.1
  have hg := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hu : 0 ≤ ∫ t in z..x, |D t| :=
    intervalIntegral.integral_nonneg hx.1 (fun _ _ => abs_nonneg _)
  rw [← intervalIntegral.integral_of_le hx.1,← intervalIntegral.integral_of_le hx.1,
    prefix_parts hx.1 hc.abs]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx.2.le) hu))
  refine intervalIntegral.integral_mono_on hx.1
    ((hp.sub continuousOn_const).abs.intervalIntegrable_of_Icc hx.1) hg.intervalIntegrable ?_
  intro y hy
  have ht : Icc z y ⊆ Icc z x := Icc_subset_Icc_right hy.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (f' := D)
    (fun _ h => hd _ (ht (by rwa [uIcc_of_le hy.1] at h)))
    ((hc.mono ht).intervalIntegrable_of_Icc hy.1)
  rw [← he]
  exact intervalIntegral.abs_integral_le_integral_abs hy.1

end CutCost

end PeriodicFronts
