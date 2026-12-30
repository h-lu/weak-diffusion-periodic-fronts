module
public import Solutions.ObservedYoung
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mean absolute deviation with the exact squared weight on both subintervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open Stationary Green TrialFlow TraceCost AnchorError
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def variance (z b : ℝ) :=
  (∫ x in (0:ℝ)..b, x^2/B x) + ∫ x in b..z, (z-x)^2/B x

def deviation (U : ℝ → ℝ) (z b : ℝ) := ∫ x in (0:ℝ)..z, |U x-U b|

theorem variance_nn (hz : z ∈ levels) (hb : b ∈ Icc 0 z) : 0 ≤ variance z b := by
  have h := shorter hz
  refine add_nonneg (intervalIntegral.integral_nonneg hb.1 (fun x hx => ?_))
    (intervalIntegral.integral_nonneg hb.2 (fun x hx => ?_))
  · exact div_nonneg (sq_nonneg _) (B_pos (levels_open (h ⟨hx.1,hx.2.trans hb.2⟩))).le
  exact div_nonneg (sq_nonneg _) (B_pos (levels_open (h ⟨hb.1.trans hx.1,hx.2⟩))).le

theorem deviation_sq (hu : Smooth U) (hz : z ∈ levels) (hb : b ∈ Icc 0 z) :
    deviation U z b ^ 2 ≤ variance z b * energy U z := by
  have hl := hb.2.trans_lt hz.2
  have hd : ContinuousOn (fun x => |U x-U b|) levels := (hu.cont.sub continuousOn_const).abs
  have ha : Icc 0 b ⊆ levels := shorter ⟨hb.1,hl⟩
  have hh : Icc b z ⊆ levels := (Icc_subset_Icc_left hb.1).trans (shorter hz)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    ((hd.mono ha).intervalIntegrable_of_Icc (μ := volume) hb.1)
    ((hd.mono hh).intervalIntegrable_of_Icc hb.2)
  have hg := intervalIntegral.integral_add_adjacent_intervals
    (((gradient_cont hu).mono ha).intervalIntegrable_of_Icc (μ := volume) hb.1)
    (((gradient_cont hu).mono hh).intervalIntegrable_of_Icc hb.2)
  rw [intervalIntegral.integral_of_le hz.1,← integral_Ico_eq_integral_Ioc] at hg
  apply discriminate (x := deviation U z b) (intervalIntegral.integral_nonneg hz.1 (fun _ _ => abs_nonneg _))
    (variance_nn hz hb)
  intro r l hr hl₀
  have hleft := (deviations hu le_rfl hl hb.1).2
  simp only [sub_zero] at hleft
  have hright := (deviations hu hb.1 hz.2 hb.2).1
  have h₁ := (mul_le_mul_of_nonneg_left hleft (show 0 ≤ 2*r*l by positivity)).trans
    (side (F := fun x => x) hu continuousOn_id le_rfl hl hb.1 r l)
  have h₂ := (mul_le_mul_of_nonneg_left hright (show 0 ≤ 2*r*l by positivity)).trans
    (side (F := fun x => z-x) hu (continuousOn_const.sub continuousOn_id) hb.1 hz.2 hb.2 r l)
  rw [deviation,← hs,variance,energy,← hg]
  linarith only [h₁,h₂]

theorem deviation_le (hu : Smooth U) (hz : z ∈ levels) (hb : b ∈ Icc 0 z) :
    deviation U z b ≤ √(variance z b) * size U z := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ √(variance z b) * size U z from
    mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (variance_nn hz hb),size_sq U hz]
  exact deviation_sq hu hz hb

end ObservedMean

end PeriodicFronts
