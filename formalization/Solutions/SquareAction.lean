module
public import Solutions.SquareEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integration by parts with both endpoint atoms and two signed costs
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

variable {F G : ℝ → ℝ}

def action (w F : ℝ → ℝ) :=
  F 1 * W w 1 - F 0 * W w 0 - ∫ t in (0:ℝ)..1, F t * deriv (W w) t

def early (w F : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (F t-F 0) * nMinus w t
def late (w F : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (F 1-F t) * nPlus w t

theorem imul {β : ℝ → ℝ} (hβ : IntegrableOn β (Icc (0:ℝ) 1))
    (hc : ContinuousOn F (Icc (0:ℝ) 1)) :
    IntervalIntegrable (fun t => F t * β t) volume 0 1 :=
  on_segment (hβ.continuousOn_mul hc isCompact_Icc) le_rfl le_rfl zero_le_one

theorem action_ibp (hw : Speed w) (hc : ContinuousOn F (Icc (0:ℝ) 1))
    (hi : ContinuousOn G (Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (G t) t) :
    action w F = ∫ t in (0:ℝ)..1, G t * W w t := by
  obtain ⟨c,h⟩ := exists_cut hw
  rw [action,h.ibp le_rfl le_rfl zero_le_one hc (hi.intervalIntegrable_of_Icc zero_le_one) hd]
  ring

theorem action_decomp (h : Cut w c) (hc : ContinuousOn F (Icc (0:ℝ) 1)) :
    action w F = W w c * (F 1-F 0) + early w F + late w F := by
  have hm := minus_int h.speed
  have hp := plus_int h.speed
  have hi := imul hm hc
  have hj := imul hp hc
  have he : (fun t => F t * deriv (W w) t) =
      fun t => F t * nPlus w t - F t * nMinus w t := by
    funext t
    rw [split_deriv,mul_sub]
  unfold action early late
  rw [he,intervalIntegral.integral_sub hj hi]
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hi
        ((on_segment hm le_rfl le_rfl zero_le_one).const_mul _),
    intervalIntegral.integral_sub ((on_segment hp le_rfl le_rfl zero_le_one).const_mul _) hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    h.mass_minus,h.mass_plus]
  ring

theorem late_bound (h : Cut w c) (hc : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a)
    (he : ∀ t ∈ Icc (0:ℝ) 1, F 1-F t ≤ 106/100*a*(1-t)) :
    late w F ≤ 106/100*a*(23/1000) := by
  have hp := plus_int h.speed
  have hi := imul hp (F := fun t => F 1-F t) (continuousOn_const.sub hc)
  have hj := imul hp (F := fun t => 1-t) (continuousOn_const.sub (continuousOn_id' _))
  have hh := intervalIntegral.integral_mono_on zero_le_one hi (hj.const_mul (106/100*a))
    (fun t ht => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he t ht) (nPlus_nonneg w t))
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.moment_plus (by positivity))

theorem early_bound (h : Cut w c) (hc : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a)
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t-F 0 ≤ 7/2*a) :
    early w F ≤ 7/2*a*(105/1000) := by
  have hm := minus_int h.speed
  have hi := imul hm (F := fun t => F t-F 0) (hc.sub continuousOn_const)
  have hh := intervalIntegral.integral_mono_on zero_le_one hi
    ((on_segment hm le_rfl le_rfl zero_le_one).const_mul (7/2*a))
    (fun t ht => mul_le_mul_of_nonneg_right (he t ht) (nMinus_nonneg w t))
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mass_bounds h.speed).1 (by positivity))

theorem early_linear (h : Cut w c) (hc : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a)
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t-F 0 ≤ 28*a*t) :
    early w F ≤ 28*a*(69/10000) := by
  have hm := minus_int h.speed
  have hi := imul hm (F := fun t => F t-F 0) (hc.sub continuousOn_const)
  have hj := imul hm (F := fun t => t) (continuousOn_id' _)
  have hh := intervalIntegral.integral_mono_on zero_le_one hi (hj.const_mul (28*a))
    (fun t ht => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he t ht) (nMinus_nonneg w t))
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.moment_minus (by positivity))

end Radial

end PeriodicFronts
