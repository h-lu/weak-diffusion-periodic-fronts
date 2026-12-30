module
public import Solutions.TrialKernelTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Linear decay of the primitive difference at the open endpoint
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

theorem partial_primitive {F R : ℝ → ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (hf : ContinuousOn F (Icc 0 1)) (hr : ContinuousOn R (Icc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, |F x| ≤ C)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, |F x - R x| ≤ T*(1-y))
    (ht : 0 ≤ T) :
    |(∫ x in (0:ℝ)..1, F x) - ∫ x in (0:ℝ)..y, R x| ≤ (C+T)*(1-y) := by
  have hi := Icc_subset_Icc (le_refl (0:ℝ)) hy.2
  have hj := Icc_subset_Icc hy.1 (le_refl (1:ℝ))
  have ha := (hf.mono hi).intervalIntegrable_of_Icc (μ := volume) hy.1
  have hb := (hr.mono hi).intervalIntegrable_of_Icc (μ := volume) hy.1
  have hc := (hf.mono hj).intervalIntegrable_of_Icc (μ := volume) hy.2
  have he : |∫ x in y..1, F x| ≤ C*(1-y) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hy.2)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact h x (hj (Ioc_subset_Icc_self (by rwa [uIoc_of_le hy.2] at hx)))
  have hh : |∫ x in (0:ℝ)..y, F x-R x| ≤ T*(1-y) := by
    have hk := mul_nonneg ht (sub_nonneg.mpr hy.2)
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := T*(1-y)) ?_) ?_
    · intro x hx
      rw [Real.norm_eq_abs]
      exact hs x (hi (Ioc_subset_Icc_self (by rwa [uIoc_of_le hy.1] at hx)))
    rw [sub_zero,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right hk hy.2
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hc,add_comm,add_sub_assoc,
    ← intervalIntegral.integral_sub ha hb,add_mul]
  exact (abs_add_le _ _).trans (add_le_add he hh)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem primitive_tail (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x)
    (hp : p ∈ Icc a b) (hy : y ∈ Icc (f.z sLow) 1)
    (hc : 0 < C) (hr : ∀ x ∈ Icc (0:ℝ) 1, |response f w p x| ≤ C) :
    |(trial d f w).primitive p 1 - (trial d f w).primitive p y| ≤
      (C + kernelBound d f w a b * C)*(1-y) := by
  have he := ha.trans_le hp.1
  have hu := right_mem_Icc.mpr (hy.1.trans hy.2)
  rw [primitive_eq hf hw he hu,primitive_eq hf hw he hy]
  apply partial_primitive (ext_level hf hy) (weighted_continuous hf hw he _)
    (weighted_continuous hf hw he _)
  · intro x hx
    have hm := cutWeight_mem (W_bounds hn hf hw he hu).1 hx.2
    rw [weighted,abs_mul,abs_of_nonneg hm.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans (hr _ hx)
  · intro x hx
    rw [weighted,weighted,← sub_mul,abs_mul,mul_right_comm _ C]
    exact mul_le_mul (kernel_change hn hf hw ha hl hp hy hx) (hr x hx)
      (abs_nonneg _) ((abs_nonneg _).trans (kernel_change hn hf hw ha hl hp hy hx))
  exact (mul_pos (kernelBound_pos hn hf hw ha (he.trans_le hp.2)) hc).le

end TrialFlow

end PeriodicFronts
