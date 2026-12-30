module
public import Solutions.SweepShares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A total variation bound after removing the lower atom
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {F H : ℝ → ℝ}

theorem late_mono (hw : Speed w) (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (h : ∀ s ∈ band, F s ≤ C * H s) : late w F ≤ C * late w H := by
  rw [late,late,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (late_int hw hF)
    ((late_int hw hH).const_mul C) (fun t ht => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (Cubic.level_mem ht)) (Cubic.nPlus_nonneg _ _)

theorem early_abs (hw : Speed w) (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (hh : ∀ s ∈ band, 0 ≤ H s) (h : ∀ s ∈ band, |F s| ≤ C) :
    |early w (fun s => H s * F s)| ≤ C * early w H := by
  refine le_trans ?_ (early_mono (F := fun s => H s * |F s|) hw
    (hH.mul hF.abs) hH fun s hs => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (h _ hs) (hh _ hs)))
  rw [early,early]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [abs_mul,abs_mul,abs_of_nonneg (hh _ (Cubic.level_mem ht)),
    abs_of_nonneg (Cubic.nMinus_nonneg _ _)]

theorem late_abs (hw : Speed w) (hF : ContinuousOn F band) (hH : ContinuousOn H band)
    (hh : ∀ s ∈ band, 0 ≤ H s) (h : ∀ s ∈ band, |F s| ≤ C) :
    |late w (fun s => H s * F s)| ≤ C * late w H := by
  refine le_trans ?_ (late_mono (F := fun s => H s * |F s|) hw
    (hH.mul hF.abs) hH fun s hs => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (h _ hs) (hh _ hs)))
  rw [late,late]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [abs_mul,abs_mul,abs_of_nonneg (hh _ (Cubic.level_mem ht)),
    abs_of_nonneg (Cubic.nPlus_nonneg _ _)]

variable (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
include hf hv hc

theorem variation :
    front f w v c (fun _ => 1) + back f w v (fun _ => 1) ≤
      64/100 * weight f w v := by
  linarith only [front_estimate hf hv hc,back_estimate hf hc.speed hv,
    mul_le_mul_of_nonneg_right (share_bounds hf hc.speed hv).2 (weight_pos hf hc.speed hv).le,
    weight_pos hf hc.speed hv]

theorem front_abs (hF : ContinuousOn F band) (h : ∀ s ∈ band, |F s| ≤ C) :
    |front f w v c F| ≤ C * front f w v c (fun _ => 1) := by
  have ha := mul_nonneg (show 0 ≤ Cubic.W w c by linarith only [hc.positive])
    (share_bounds hf hc.speed hv).1
  simp only [front,mul_one]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left (h sHigh high_band) ha,
    late_abs hc.speed hF (profile_cont hf hv) (fun _ hs => (profile_unit hf hv hs).1) h,
    early_abs hc.speed hF (good_cont hf hv w) (fun _ _ => le_max_right _ _) h]

omit hc in
theorem back_abs (hw : Speed w) (hF : ContinuousOn F band) (h : ∀ s ∈ band, |F s| ≤ C) :
    |back f w v F| ≤ C * back f w v (fun _ => 1) := by
  simp only [back,mul_one]
  exact early_abs hw hF (bad_cont hf hv w) (fun _ _ => le_max_right _ _) h

end Sweep

end PeriodicFronts
