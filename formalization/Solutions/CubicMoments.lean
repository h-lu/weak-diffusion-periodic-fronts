module
public import Solutions.CubicVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided moments of the derivative and the decomposition at the minimum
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

theorem moment_minus_eq :
    (∫ t in (0:ℝ)..1, t*nMinus w t) = (∫ t in (0:ℝ)..c, W w t) - c * W w c := by
  have hi := minus_int h.speed
  have he : (∫ t in (0:ℝ)..c, t*nMinus w t) = ∫ t in (0:ℝ)..c, -(t*deriv (W w) t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h.mem.1
    intro t ht
    simp only [h.minus_before ht,mul_neg]
  have hr := h.ibp (g := fun t => t) (G := fun _ => 1)
    le_rfl h.mem.2 h.mem.1 continuousOn_id intervalIntegrable_const (fun t _ => hasDerivAt_id' t)
  simp only [one_mul,zero_mul,sub_zero] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((on_segment hi le_rfl h.mem.2 h.mem.1).continuousOn_mul
      (show ContinuousOn (fun t : ℝ => t) _ from continuousOn_id))
    ((on_segment hi h.mem.1 le_rfl h.mem.2).continuousOn_mul continuousOn_id),
    h.minus_tail le_rfl le_rfl h.mem.2 (fun t => t),add_zero,he,intervalIntegral.integral_neg,
    hr,neg_sub]

theorem moment_plus_eq :
    (∫ t in (0:ℝ)..1, (1-t)*nPlus w t) = (∫ t in c..1, W w t) - (1-c)*W w c := by
  have hi := plus_int h.speed
  have hc : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  have he : (∫ t in c..1, (1-t)*nPlus w t) = ∫ t in c..1, (1-t)*deriv (W w) t := by
    apply intervalIntegral.integral_congr_Ioo_of_le h.mem.2
    intro t ht
    simp only [h.plus_after ht]
  have hr := h.ibp (g := fun t => 1-t) (G := fun _ => -1)
    h.mem.1 le_rfl h.mem.2 hc.continuousOn intervalIntegrable_const
    (fun t _ => (hasDerivAt_id' t).const_sub 1)
  simp only [neg_one_mul,sub_self,zero_mul,zero_sub,intervalIntegral.integral_neg] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((on_segment hi le_rfl h.mem.2 h.mem.1).continuousOn_mul hc.continuousOn)
    ((on_segment hi h.mem.1 le_rfl h.mem.2).continuousOn_mul hc.continuousOn),
    h.plus_head le_rfl le_rfl h.mem.1 (fun t => 1-t),zero_add,he,hr]
  ring

theorem W_integral_floor (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (b-a)*(525/1000) ≤ ∫ t in a..b, W w t := by
  have hl := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := (525/1000:ℝ)))
    (W_int h.speed ha hb hab) (fun _ ht => h.positive.le.trans (h.minimum (Icc_subset_Icc ha hb ht)))
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hl

theorem moment_minus : (∫ t in (0:ℝ)..1, t*nMinus w t) ≤ 69/10000 := by
  rw [h.moment_minus_eq]
  have he := intervalIntegral.integral_add_adjacent_intervals (W_int h.speed le_rfl h.mem.2 h.mem.1)
    (W_int h.speed h.mem.1 (by norm_num) h.loc.2)
  linarith only [he,integral_minus_bound h.speed,h.W_integral_floor h.mem.1 (by norm_num) h.loc.2,
    mul_le_mul_of_nonneg_left h.positive.le h.mem.1]

theorem moment_plus : (∫ t in (0:ℝ)..1, (1-t)*nPlus w t) ≤ 23/1000 := by
  rw [h.moment_plus_eq]
  have he := intervalIntegral.integral_add_adjacent_intervals (W_int h.speed (by norm_num) h.mem.2 h.loc.1)
    (W_int h.speed h.mem.1 le_rfl h.mem.2)
  linarith only [he,integral_plus_bound h.speed,h.W_integral_floor (by norm_num) h.mem.2 h.loc.1,
    mul_le_mul_of_nonneg_left h.positive.le (sub_nonneg.mpr h.mem.2)]

theorem weight_split (ht : t ∈ Icc (0:ℝ) 1) :
    W w t / W w c = 1 + (∫ v in t..1, nMinus w v / W w c) +
      ∫ v in (0:ℝ)..t, nPlus w v / W w c := by
  have hn : 0 < W w c := lt_trans (by norm_num) h.positive
  have h₁ := on_segment (minus_int h.speed) le_rfl ht.2 ht.1
  have h₂ := on_segment (plus_int h.speed) le_rfl ht.2 ht.1
  have hi := intervalIntegral.integral_add_adjacent_intervals h₁
    (on_segment (minus_int h.speed) ht.1 le_rfl ht.2)
  rw [h.mass_minus] at hi
  have hd := h.deriv_integral le_rfl ht.2 ht.1
  have he : deriv (W w) = fun t => nPlus w t - nMinus w t := funext (split_deriv w)
  rw [he,intervalIntegral.integral_sub h₂ h₁] at hd
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div]
  field_simp
  <;> linarith only [hi,hd]

theorem normalized :
    (∫ t in (0:ℝ)..1, nMinus w t / W w c) ≤ 20/100 ∧
    (∫ t in (0:ℝ)..1, t*(nMinus w t / W w c)) ≤ 14/1000 ∧
    (∫ t in (0:ℝ)..1, (1-t)*(nPlus w t / W w c)) ≤ 46/1000 := by
  have hn : 0 < W w c := lt_trans (by norm_num) h.positive
  simp only [← mul_div_assoc,intervalIntegral.integral_div,div_le_iff₀ hn]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [(mass_bounds h.speed).1,h.moment_minus,h.moment_plus,h.positive]

end Cut

end Cubic
end PeriodicFronts
