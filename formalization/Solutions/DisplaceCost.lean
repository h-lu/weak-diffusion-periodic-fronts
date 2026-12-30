module
public import Solutions.DisplaceChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two bounds on the loss of contact in the low potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Observation
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d)
include hf

theorem cost_decrease (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    B y * (f.M y + f.r sLow) ≤ B x * (f.M x + f.r sLow) := by
  have hh : AntitoneOn (shapeCost f.evenSlope (f.r sLow)) levels := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun _ hv => (shapeCost_deriv hf.slope_cont _ (levels_open hv)).continuousAt.continuousWithinAt)
      (fun _ hv => (shapeCost_deriv hf.slope_cont _ (levels_open (interior_subset hv))).differentiableAt.differentiableWithinAt)
    intro v hv
    have h := hf.position_nonneg low_band (interior_subset hv)
    rw [Shape.positionAt,hf.position _ (interior_subset hv)] at h
    rw [(shapeCost_deriv hf.slope_cont _ (levels_open (interior_subset hv))).deriv]
    linarith only [h]
  rw [hf.profile (levels_open hy),hf.profile (levels_open hx),
    ← shapeCost_eq _ _ (levels_open hx),← shapeCost_eq _ _ (levels_open hy)]
  exact hh hx hy hxy

theorem cost_chord (hx : x ∈ levels) (hxz : x ≤ f.z sLow) :
    f.z sLow * (B (f.z sLow) * (f.M (f.z sLow) + f.r sLow) - B x * (f.M x + f.r sLow))
      ≥ |d| * (x^2 - (f.z sLow)^2) := by
  have hz := hf.level low_band
  have hi := level_between zero_level hz
  let F := fun y => f.z sLow * shapeCost f.evenSlope (f.r sLow) y + |d| * y^2
  have hd (y : ℝ) (hy : y ∈ levels) : HasDerivAt F
      (f.z sLow * (-2*shapePosition f.evenSlope (f.r sLow) y) + |d| * (2*y)) y := by
    refine (((shapeCost_deriv hf.slope_cont _ (levels_open hy)).const_mul _).fun_add
      (((hasDerivAt_id' y).pow 2).const_mul |d|)).congr_deriv ?_
    norm_num
  have hm : MonotoneOn F (Icc 0 (f.z sLow)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y (hi hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hi (interior_subset hy))).differentiableAt.differentiableWithinAt)
    intro y hy
    have he := interior_subset hy
    rw [(hd y (hi he)).deriv]
    have hc := chord hf (hi he) hz he.2 sLow
    rw [hf.crossing low_band,Shape.positionAt,hf.position _ (hi he)] at hc
    linarith only [hc]
  have hu := hm ⟨hx.1,hxz⟩ (right_mem_Icc.mpr hz.1) hxz
  unfold F at hu
  rw [shapeCost_eq _ _ (levels_open hx),shapeCost_eq _ _ (levels_open hz),
    ← hf.profile (levels_open hx),← hf.profile (levels_open hz)] at hu
  linarith only [hu]

end Observation

end PeriodicFronts
