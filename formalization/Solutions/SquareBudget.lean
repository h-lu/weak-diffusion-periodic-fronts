module
public import Solutions.SquareAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed cost estimates for small and large terminal displacements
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

theorem action_sub (hw : Speed w) (hf : ContinuousOn F (Icc (0:ℝ) 1))
    (hg : ContinuousOn G (Icc (0:ℝ) 1)) :
    action w (fun t => F t - G t) = action w F - action w G := by
  obtain ⟨c,hc⟩ := exists_cut hw
  simp only [action,sub_mul]
  rw [intervalIntegral.integral_sub (imul hc.deriv_int hf) (imul hc.deriv_int hg)]
  ring

theorem budget (hw : Speed w) (hc : ContinuousOn F (Icc (0:ℝ) 1)) (ha : 0 ≤ a)
    (h₀ : 0 ≤ F 0) (hl : ∀ t ∈ Icc (0:ℝ) 1, F 1-F t ≤ 106/100*a*(1-t))
    (hs : (F 1 ≤ -(3/4)*a ∧ ∀ t ∈ Icc (0:ℝ) 1, F t-F 0 ≤ 7/2*a) ∨
      (F 1 ≤ -(1/2)*a ∧ ∀ t ∈ Icc (0:ℝ) 1, F t-F 0 ≤ 28*a*t)) :
    action w F ≤ -(1/1000)*a := by
  obtain ⟨c,h⟩ := exists_cut hw
  rw [action_decomp h hc]
  have hh := late_bound h hc ha hl
  have hn : 0 ≤ W w c := le_trans (by norm_num) h.positive.le
  have hp := mul_le_mul_of_nonneg_right h.positive.le ha
  have hq := mul_nonneg hn h₀
  rcases hs with ⟨he,hb⟩|⟨he,hb⟩
  · linarith only [early_bound h hc ha hb,hh,hp,hq,ha,mul_le_mul_of_nonneg_left he hn]
  linarith only [early_linear h hc ha hb,hh,hp,hq,ha,mul_le_mul_of_nonneg_left he hn]

namespace Base
variable (h : Base d w f)
include h

theorem early_exp (hy : y ∈ levels) (hb : 0 ≤ b) (ht : t ∈ Icc (0:ℝ) 1)
    (he : x ≤ b * exp (growth f w * (1-t))) :
    lowGap f w y * x ≤ 7/2 * (highGap f w y * b) := by
  have hi := (mean_inside h.valid h.speed hy).1
  have hg := Real.exp_le_exp.mpr
    (mul_le_of_le_one_right h.rate_nonneg (sub_le_self 1 ht.1))
  have hv := he.trans (mul_le_mul_of_nonneg_left hg hb)
  linarith only [mul_le_mul_of_nonneg_left hv hi.le,mul_le_mul_of_nonneg_right (h.ratio hy).2 hb]

theorem early_cap (hy : y ∈ levels) (hb : span f ≤ 8*b) (ht : 0 ≤ t)
    (he : x ≤ length f * t) :
    lowGap f w y * x ≤ 28 * (highGap f w y * b) * t := by
  obtain ⟨hi,hj⟩ := mean_inside h.valid h.speed hy
  linarith only [mul_le_mul_of_nonneg_left he hi.le,mul_le_mul_of_nonneg_right
    (h.gap_length hy) ht,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hj.le) ht]

theorem excess_length (hb : 0 ≤ b) (ht : t ∈ Icc (0:ℝ) 1)
    (he : x ≤ b * exp (growth f w * (1-t))) :
    x-b ≤ 106/100*b*(1-t) := by
  linarith only [he,mul_le_mul_of_nonneg_left (exp_segment h.rate_upper ht) hb]

end Base

end Radial

end PeriodicFronts
