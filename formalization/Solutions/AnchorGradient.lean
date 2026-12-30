module
public import Solutions.ShiftEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted derivative cost on the observation interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def gradient (U : ℝ → ℝ) (x : ℝ) := B x * deriv U x ^ 2
def energy (U : ℝ → ℝ) (z : ℝ) := ∫ x in Ico 0 z, gradient U x
def size (U : ℝ → ℝ) (z : ℝ) := √(energy U z)

theorem gradient_cont (hu : Smooth U) : ContinuousOn (gradient U) levels :=
  B_cont.continuousOn.mul (hu.diff.cont.pow _)

theorem gradient_pos (U : ℝ → ℝ) (hx : x ∈ levels) : 0 ≤ gradient U x :=
  mul_nonneg (B_pos (levels_open hx)).le (sq_nonneg _)

theorem gradient_int (hu : Smooth U) (hz : z ∈ levels) : IntegrableOn (gradient U) (Ico 0 z) :=
  (((gradient_cont hu).mono (shorter hz)).integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem energy_pos (U : ℝ → ℝ) (hz : z ∈ levels) : 0 ≤ energy U z :=
  setIntegral_nonneg measurableSet_Ico (fun _ hx => gradient_pos U (short hz hx))

theorem size_sq (U : ℝ → ℝ) (hz : z ∈ levels) : size U z ^ 2 = energy U z :=
  sq_sqrt (energy_pos U hz)

theorem decompose (hu : Smooth U) (hz : z ∈ levels) :
    cost U z = size U z ^ 2 + ∫ x in Ico 0 z, U x ^ 2 := by
  have hi : IntegrableOn (fun x => U x ^ 2) (Ico 0 z) := ((((hu.cont.pow 2).mono (shorter hz)).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ico_subset_Icc_self)
  rw [size_sq U hz,energy,← integral_add (gradient_int hu hz) hi]
  rfl

theorem gradient_sub (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z) (hab : a ≤ b) :
    (∫ x in a..b, gradient U x) ≤ energy U z := by
  rw [intervalIntegral.integral_of_le hab,← integral_Ico_eq_integral_Ioc]
  refine setIntegral_mono_set (gradient_int hu hz) ?_ (Ico_subset_Ico ha hb).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact gradient_pos U (short hz hx)

/-- Apply the local square estimate from SegmentEnergy before adding the value contribution. -/
theorem gradient_test (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z)
    (hab : a ≤ b) (D l : ℝ) :
    2*D*l*(U b-U a) - D^2*(distance b-distance a) ≤ l^2 * energy U z := by
  let H := fun x => 2*D*l*U x - D^2*distance x
  let J := fun x => 2*D*l*deriv U x - D^2*(1/B x)
  have hi := (Icc_subset_Icc ha hb).trans (shorter hz)
  have hd {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt H (J x) x :=
    ((hu.d (hi hx)).const_mul _).fun_sub ((distance_rate (hi hx)).const_mul _)
  have hc : ContinuousOn J (Icc a b) :=
    (continuousOn_const.mul (hu.diff.cont.mono hi)).sub
      (continuousOn_const.mul (continuousOn_const.div B_cont.continuousOn
        (fun _ hx => (B_pos (levels_open (hi hx))).ne')))
  have hg := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show ContinuousOn H (Icc a b) from fun _ hx => (hd hx).continuousAt.continuousWithinAt)
    (fun _ hx => hd (Ioo_subset_Icc_self hx)) hg
  have hj := ((gradient_cont hu).mono hi).intervalIntegrable_of_Icc (μ := volume) hab
  have he := intervalIntegral.integral_mono_on hab hg (hj.const_mul (l^2)) (by
    intro x hx
    have h₁ := Reset.Law.segment_square (D := D) (l := l) zero_le_one
      (B_pos (levels_open (hi hx))) le_rfl (deriv U x)
    change J x ≤ l^2 * gradient U x
    simpa only [J,gradient,mul_one,one_mul] using h₁)
  rw [hh,intervalIntegral.integral_const_mul] at he
  dsimp only [H] at he
  linarith only [he,mul_le_mul_of_nonneg_left (gradient_sub hu hz ha hb hab) (sq_nonneg l)]

end AnchorError

end PeriodicFronts
