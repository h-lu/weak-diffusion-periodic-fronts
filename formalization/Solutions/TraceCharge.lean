module
public import Solutions.TraceObservations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Charging the excess of a trace to the early inverse hyperbolic moment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Sweep
variable {F R : ℝ → ℝ}

theorem Limits.early_cost (h : Limits F a H X) (hw : Speed w) (hX : 0 ≤ X)
    (hR : ContinuousOn R band) (hr : ∀ s ∈ band, 0 ≤ R s) (hc : 0 ≤ C)
    (hb : ∀ s ∈ band, R s ≤ C) :
    Sweep.early w (fun s => R s * F s) ≤ a*H * Sweep.early w R + a*X*C * (255/1000) := by
  have ha := h.pos
  have he : IntervalIntegrable (fun t => Reset.extent t * Cubic.nMinus w t)
      volume 0 1 := (Cubic.arsinh_moment hw).1
  have hi := (early_int hw hR).const_mul (a*H)
  have hj := he.const_mul (a*X*C)
  have hm : (∫ t in (0:ℝ)..1, Reset.extent t * Cubic.nMinus w t) ≤ 255/1000 :=
    (Cubic.arsinh_moment hw).2
  refine le_trans ?_ (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hm
      (show 0 ≤ a*X*C by positivity)))
  unfold Sweep.early
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (early_int hw
    (hR.mul h.cont)) (hi.add hj) ?_
  intro t ht
  have hs := Cubic.level_mem (Ioo_subset_Icc_self ht)
  have ht' : 0 ≤ Reset.extent t := by
    have ht₀ := ht.1
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (by positivity)) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.early _ ht) (hr _ hs))
    (Cubic.nMinus_nonneg w t)
  have h₂ := mul_le_mul_of_nonneg_right (hb _ hs)
    (mul_nonneg (show 0 ≤ a*X*Reset.extent t by positivity) (Cubic.nMinus_nonneg w t))
  dsimp only
  linarith only [h₁,h₂]

theorem Limits.late_cost (h : Limits F a H X) (hw : Speed w) (hR : ContinuousOn R band)
    (hr : ∀ s ∈ band, 0 ≤ R s) :
    Sweep.late w (fun s => R s * F s) ≤ a*H * Sweep.late w R := by
  rw [Sweep.late,Sweep.late,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (late_int hw (hR.mul h.cont)) ((late_int hw hR).const_mul _) ?_
  intro t ht
  rcases lt_or_ge t (387/1000) with hl|hl
  · simp only [Cubic.plus_zero hw ⟨ht.1,hl⟩,mul_zero,le_refl]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.late t (Ioo_subset_Ioc_self ht) hl) (hr _ (Cubic.level_mem (Ioo_subset_Icc_self ht))))
    (Cubic.nPlus_nonneg w t)
  linarith only [he]

theorem front_negative (f : Shape) (w F : ℝ → ℝ) (v c : ℝ) :
    front f w v c (fun s => -F s) = -front f w v c F := by
  simp only [front,Sweep.early,late,mul_neg,neg_mul,intervalIntegral.integral_neg]
  ring

theorem back_negative (f : Shape) (w F : ℝ → ℝ) (v : ℝ) :
    back f w v (fun s => -F s) = -back f w v F := by
  simp only [back,Sweep.early,mul_neg,neg_mul,intervalIntegral.integral_neg]

end TraceCost

end PeriodicFronts
