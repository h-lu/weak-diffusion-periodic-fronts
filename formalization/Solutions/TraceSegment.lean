module
public import Solutions.SegmentEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A two-point trace bound on the inner interval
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

variable {U : ℝ → ℝ}

def density (U : ℝ → ℝ) (x : ℝ) := B x * deriv U x ^ 2 + U x ^ 2

def cost (U : ℝ → ℝ) (z : ℝ) := ∫ x in Ico 0 z, density U x

theorem density_cont (hu : Smooth U) : ContinuousOn (density U) levels :=
  (B_cont.continuousOn.mul (hu.diff.cont.pow _)).add (hu.cont.pow _)

theorem density_nonneg (U : ℝ → ℝ) (hx : x ∈ levels) : 0 ≤ density U x :=
  add_nonneg (mul_nonneg (B_pos (levels_open hx)).le (sq_nonneg _)) (sq_nonneg _)

theorem shorter (hz : z ∈ levels) : Icc 0 z ⊆ levels :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt hz.2⟩

theorem density_int (hu : Smooth U) (hz : z ∈ levels) :
    IntegrableOn (density U) (Ico 0 z) :=
  (((density_cont hu).mono (shorter hz)).integrableOn_compact isCompact_Icc).mono_set
    Ico_subset_Icc_self

theorem cost_nonneg (U : ℝ → ℝ) (hz : z ∈ levels) : 0 ≤ cost U z :=
  setIntegral_nonneg measurableSet_Ico (fun _ hx =>
    density_nonneg U (shorter hz (Ico_subset_Icc_self hx)))

theorem subcost (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z) (hab : a ≤ b) :
    (∫ x in a..b, density U x) ≤ cost U z := by
  rw [intervalIntegral.integral_of_le hab,← integral_Ico_eq_integral_Ioc]
  refine setIntegral_mono_set (density_int hu hz) ?_ (Ico_subset_Ico ha hb).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact density_nonneg U (shorter hz (Ico_subset_Icc_self hx))

theorem segment_linear (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z)
    (hab : a ≤ b) (D l : ℝ) :
    2*D*l*(U b-U a) - D^2*(distance b-distance a) ≤ l^2 * cost U z := by
  let F := fun x => 2*D*l*U x - D^2*distance x
  let J := fun x => 2*D*l*deriv U x - D^2*(1/B x)
  have hi := (Icc_subset_Icc ha hb).trans (shorter hz)
  have hd {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt F (J x) x :=
    ((hu.d (hi hx)).const_mul _).fun_sub ((distance_rate (hi hx)).const_mul _)
  have hc : ContinuousOn J (Icc a b) :=
    (continuousOn_const.mul (hu.diff.cont.mono hi)).sub
      (continuousOn_const.mul (continuousOn_const.div B_cont.continuousOn
        (fun _ hx => (B_pos (levels_open (hi hx))).ne')))
  have hg := hc.intervalIntegrable_of_Icc (μ := volume) hab
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show ContinuousOn F (Icc a b) from fun _ hx => (hd hx).continuousAt.continuousWithinAt)
    (fun _ hx => hd (Ioo_subset_Icc_self hx)) hg
  have hj := ((density_cont hu).mono hi).intervalIntegrable_of_Icc (μ := volume) hab
  have he := intervalIntegral.integral_mono_on hab hg (hj.const_mul (l^2)) (by
    intro x hx
    have hh' := Reset.Law.segment_square (D := D) (l := l) zero_le_one
      (B_pos (levels_open (hi hx))) le_rfl (deriv U x)
    change J x ≤ l^2 * density U x
    unfold J density
    linarith only [hh',sq_nonneg (l*U x)])
  rw [hh,intervalIntegral.integral_const_mul] at he
  dsimp only [F] at he
  linarith only [he,mul_le_mul_of_nonneg_left (subcost hu hz ha hb hab) (sq_nonneg l)]

theorem segment (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z)
    (hab : a ≤ b) :
    (U b-U a)^2 ≤ cost U z * (distance b-distance a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  have hi := (Icc_subset_Icc ha hb).trans (shorter hz)
  have hp := sub_pos.mpr (Reset.distance_inc (hi (left_mem_Icc.mpr hlt.le))
    (hi (right_mem_Icc.mpr hlt.le)) hlt)
  apply le_of_mul_le_mul_right _ hp
  linarith only [segment_linear hu hz ha hb hlt.le (U b-U a) (distance b-distance a)]

end TraceCost

end PeriodicFronts
