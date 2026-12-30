module
public import Solutions.ResidualBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Clipped linear weights on a subinterval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

theorem int_cut (k l r : ℝ) : IntegrableOn (cutWeight k) (Ico l r) :=
  (cutWeight_cont k).integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem cut_mass (hlr : l ≤ r) :
    (∫ y in Ico l r, cutWeight k y) ≤ min (r-l) ((r-l)*(1-(l+r)/2)/k) := by
  refine le_min ?_ ?_
  · have he := setIntegral_mono_on (int_cut k l r)
      (integrableOn_const (C := (1:ℝ)) measure_Ico_lt_top.ne)
      measurableSet_Ico (fun _ _ => min_le_left _ _)
    rwa [setIntegral_const,volume_real_Ico,max_eq_left (sub_nonneg.mpr hlr),smul_eq_mul,
      mul_one] at he
  have hi : IntegrableOn (fun y : ℝ => 1-y) (Ico l r) :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self
  refine (setIntegral_mono_on (int_cut k l r) (hi.div_const k) measurableSet_Ico
    (fun _ _ => min_le_right _ _)).trans_eq ?_
  rw [integral_div,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

theorem ramp (hf : IntegrableOn F (Ico 0 z)) (ht : 0 ≤ T)
    (hk : 0 < k) (hlr : l ≤ r) (hr : r ≤ 1) (ha : 0 ≤ a)
    (he : ∀ y ∈ Ico 0 z, y ∈ Ico l r → F y ≤ cutWeight k y*a*T)
    (hc : min (r-l) ((r-l)*(1-(l+r)/2)/k)*a ≤ C) :
    Cell F z T l r C := by
  refine comparison hf ht ((int_cut k l r).mul_const a)
    (fun _ hy => mul_nonneg (cutWeight_mem hk (hy.2.le.trans hr)).1 ha) he ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (cut_mass hlr) ha).trans hc

end Residual

end PeriodicFronts
