module
public import Solutions.JointTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-!
# Weighted exterior deviation on every compact prefix
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def swing (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  density f x * CutCost.pressDist f w x

def pull (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  tail f x * |deriv (press f w) x|

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf

theorem tail_smooth (hx : x ∈ Ico (f.z sLow) 1) :
    ContinuousOn (tail f) (Icc (f.z sLow) x) :=
  fun _ hy => (tail_deriv hf (outer_pos hn hf (outside_seg hx hy))).continuousAt.continuousWithinAt

include hr

theorem prefix_le (hx : x ∈ Ico (f.z sLow) 1) :
    (∫ y in Ioc (f.z sLow) x, swing f w y) ≤ ∫ y in Ioc (f.z sLow) x, pull f w y := by
  let z := f.z sLow
  let D := fun y => |deriv (press f w) y|
  have hi : Icc z x ⊆ Ico z 1 := outside_seg hx
  have ho : ∀ y ∈ Icc z x, y ∈ Ioo (0:ℝ) 1 := fun _ hy => outer_pos hn hf (hi hy)
  have hg : ContinuousOn D (Icc z x) := ((hr.grad_out hn hf).mono hi).abs
  have hc : ContinuousOn (press f w) (Icc z x) :=
    fun _ hy => (hr.pressure_at (ho _ hy)).continuousAt.continuousWithinAt
  have hd := (density_cont hf).mono (show Icc z x ⊆ levels from fun _ hy => outer_mem hf (hi hy))
  have hu := hg.intervalIntegrable_of_Icc (μ := volume) hx.1
  have hv := intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc
  have ht := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := tail f) (u' := fun y => -density f y) (v := fun y => ∫ t in z..y, D t)
    (v' := D) (a := z) (b := x)
    (by rw [uIcc_of_le hx.1]; exact tail_smooth hn hf hx) hv
    (fun y hy => tail_deriv hf (ho y (Ioo_subset_Icc_self (by
      rwa [min_eq_left hx.1,max_eq_right hx.1] at hy)))) ?_
    (hd.neg.intervalIntegrable_of_Icc hx.1) hu
  · simp only [intervalIntegral.integral_same,mul_zero,sub_zero,neg_mul,
      intervalIntegral.integral_neg,sub_neg_eq_add] at ht
    have h₁ := (tail_eq hf (outer_mem hf hx)).symm
    have h₂ : 0 ≤ tail f x := by
      rw [← h₁]
      exact setIntegral_nonneg measurableSet_Ico
        (fun _ hy => (density_pos hf (Ico_subset_Ico_left (outer_mem hf hx).1 hy)).le)
    have h₃ : 0 ≤ ∫ t in z..x, D t :=
      intervalIntegral.integral_nonneg hx.1 (fun _ _ => abs_nonneg _)
    rw [← intervalIntegral.integral_of_le hx.1,← intervalIntegral.integral_of_le hx.1]
    unfold pull
    change _ ≤ ∫ y in z..x, tail f y * D y
    rw [ht]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h₂ h₃))
    have hij : ContinuousOn (swing f w) (Icc z x) :=
      hd.mul (hc.sub continuousOn_const).abs
    have hv' := hv
    rw [uIcc_of_le hx.1] at hv'
    refine intervalIntegral.integral_mono_on hx.1 (hij.intervalIntegrable_of_Icc hx.1)
      ((hd.mul hv').intervalIntegrable_of_Icc hx.1) ?_
    intro y hy
    apply mul_le_mul_of_nonneg_left _ (density_pos hf (outer_mem hf (hi hy))).le
    have hs : Icc z y ⊆ Icc z x := Icc_subset_Icc_right hy.2
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := press f w)
      (f' := deriv (press f w)) (fun _ h => hr.pressure_at
        (ho _ (hs (by rwa [uIcc_of_le hy.1] at h))))
      (((hr.grad_out hn hf).mono (hs.trans hi)).intervalIntegrable_of_Icc hy.1)
    rw [CutCost.pressDist,← he]
    exact intervalIntegral.abs_integral_le_integral_abs hy.1
  rw [min_eq_left hx.1,max_eq_right hx.1]
  intro y hy
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hy)
    (hg.continuousAt (Icc_mem_nhds hy.1 hy.2))

end JointMass

end PeriodicFronts
