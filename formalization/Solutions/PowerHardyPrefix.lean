module
public import Solutions.MeanTracePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exterior estimate from a nonnegative differentiable potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U D E F : ℝ → ℝ}

theorem prefix_bound (hx : x ∈ Ico z 1)
    (h : ∀ t ∈ Icc z x, HasDerivAt U (D t) t)
    (hd : ContinuousOn D (Icc z x)) (hp : 0 ≤ U x)
    (hi : IntegrableOn E (Ioc z x)) (hj : IntegrableOn F (Ioc z x))
    (he : ∀ t ∈ Icc z x, F t ≤ U t - (1-t)*D t + E t) :
    (∫ y in Ioc z x, F y) ≤ (1-z)*U z + ∫ y in Ioc z x, E y := by
  have hu : ContinuousOn U (Icc z x) := fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun t => (1-t)*D t-U t) (Icc z x) :=
    ((continuousOn_const.sub continuousOn_id).mul hd).sub hu
  have ht : ∀ t ∈ Ioo z x, HasDerivAt (fun y => (1-y)*U y) ((1-t)*D t-U t) t := by
    intro t ht
    refine (((hasDerivAt_id' t).const_sub 1).fun_mul
      (h t (Ioo_subset_Icc_self ht))).congr_deriv ?_
    ring
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (show ContinuousOn (fun y => (1-y)*U y) (Icc z x) from
      (continuousOn_const.sub continuousOn_id).mul hu)
    ht (hv.intervalIntegrable_of_Icc hx.1)
  rw [intervalIntegral.integral_of_le hx.1] at ha
  have hk : IntegrableOn (fun t => (1-t)*D t-U t) (Ioc z x) := (hv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm := setIntegral_mono_on (hj.add hk) hi measurableSet_Ioc (by
    intro t ht
    simp only [Pi.add_apply]
    linarith only [he t (Ioc_subset_Icc_self ht)])
  simp only [Pi.add_apply] at hm
  rw [integral_add hj hk,ha] at hm
  linarith only [hm,mul_nonneg (sub_nonneg.mpr hx.2.le) hp]

theorem bound (h₁ : z < 1)
    (h : ∀ x ∈ Ico z 1, HasDerivAt U (D x) x)
    (hd : ContinuousOn D (Ico z 1)) (hp : ∀ x ∈ Ico z 1, 0 ≤ U x)
    (hi : IntegrableOn E (Ico z 1)) (hj : IntegrableOn F (Ico z 1))
    (he : ∀ x ∈ Ico z 1, F x ≤ U x - (1-x)*D x + E x) :
    (∫ y in Ico z 1, F y) ≤ (1-z)*U z + ∫ y in Ico z 1, E y := by
  apply le_of_tendsto_of_tendsto (CutCost.left_int h₁ hj)
    ((CutCost.left_int h₁ hi).const_add ((1-z)*U z))
  filter_upwards [Ico_mem_nhdsLT h₁] with x hx
  have hs := outside_seg hx
  exact prefix_bound hx (fun _ ht => h _ (hs ht)) (hd.mono hs) (hp x hx)
    (hi.mono_set (Ioc_subset_Icc_self.trans hs))
    (hj.mono_set (Ioc_subset_Icc_self.trans hs)) (fun _ ht => he _ (hs ht))

end PowerHardy

end PeriodicFronts
