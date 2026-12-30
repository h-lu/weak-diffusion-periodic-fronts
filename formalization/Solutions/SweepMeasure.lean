module
public import Solutions.SweepSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The response expansion with a short difference near the upper atom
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

variable {F : ℝ → ℝ}

variable (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
include hf hv

theorem centered_late (hw : Speed w) (hF : ContinuousOn F band) :
    late w (fun s => centeredProfile f w v s * F s) =
    late w (fun s => profile f v s * F s) - share f w v * late w F := by
  simp only [centeredProfile,sub_mul]
  rw [late_sub (F := fun s => profile f v s * F s) (H := fun s => share f w v * F s)
    hw ((profile_cont hf hv).mul hF) (continuousOn_const.mul hF),late_scaled]

include hc

theorem action_decompose (hF : ContinuousOn F band) :
    action f w v F = Cubic.W w 0 * ((1-share f w v) * F sLow) +
      (front f w v c F - back f w v F) + share f w v * localGap w F := by
  rw [action_split hf hc.speed hv hF,front,localGap_eq hc hF,centered_late hf hv hc.speed hF]
  linarith only [front_back hf hv hc.speed hF]

omit hv in
theorem response_decompose (hp : 0 < p) (hy : y ∈ levels) :
    let v := velocity f w y p
    let F := TrialFlow.signal f w
    (TrialFlow.trial d f w).response p y * weight f w v =
      front f w v c F - back f w v F + share f w v * localGap w F := by
  have hu := velocity_pos hf hc.speed (levels_open hy) hp
  dsimp only
  rw [response_action hf hc.speed hp hy,div_mul_cancel₀ _ (weight_pos hf hc.speed hu).ne',
    action_decompose hf hu hc (signal_cont hf hc.speed),
    show TrialFlow.signal f w sLow = 0 by simp [TrialFlow.signal],mul_zero,mul_zero,zero_add]

theorem front_nonneg (hF : ∀ s ∈ band, 0 ≤ F s) :
    0 ≤ front f w v c F := by
  have ha := mul_nonneg (show 0 ≤ Cubic.W w c by linarith only [hc.positive])
    (share_bounds hf hc.speed hv).1
  exact add_nonneg (add_nonneg (mul_nonneg ha (hF _ high_band))
    (late_pos (fun _ hs => mul_nonneg (profile_unit hf hv hs).1 (hF _ hs)) _))
    (early_pos (fun _ hs => mul_nonneg (le_max_right _ _) (hF _ hs)) _)

omit hf hv hc in
theorem back_nonneg (f : Shape) (w : ℝ → ℝ) (v : ℝ) (hF : ∀ s ∈ band, 0 ≤ F s) :
    0 ≤ back f w v F :=
  early_pos (fun _ hs => mul_nonneg (le_max_right _ _) (hF _ hs)) _

theorem total_signed :
    front f w v c (fun _ => 1) - back f w v (fun _ => 1) =
      weight f w v - Cubic.W w 0*(1-share f w v) := by
  have he := action_decompose hf hv hc (F := fun _ => 1) continuousOn_const
  rw [action_one hf hc.speed hv,mul_one,localGap] at he
  simp only [sub_self,late,zero_mul,intervalIntegral.integral_zero,mul_zero,add_zero] at he
  linarith only [he]

end Sweep

end PeriodicFronts
