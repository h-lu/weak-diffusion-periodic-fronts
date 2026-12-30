module
public import Solutions.MovingDifferentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The slope equation and its physical normalization at each observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
include h hl hw

theorem double_time (hx : x ∈ openLevels) (t : ℝ) :
    HasDerivAt (fun τ => anchored (anchored (G τ).u) x) (value (G t) w x) t := by
  have hy : |x| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hx⟩
  have hd := (((h.averaged hl hw t).2.2 _ hy).2.const_mul (-B x)).div_const 2
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · dsimp only
    rw [double_eq (h.readout u) hx,Shape.M_abs]
  rw [value,← moment_abs 1 w (h.readout t).regular hx,first hw (h.valid t) hy,
    show B |x| = B x by simp [B,sq_abs]]
  ring

theorem primitive_time (hx : x ∈ openLevels) (t : ℝ) :
    HasDerivAt (fun τ => anchored (G τ).u x) (gradient (G t) w x) t := by
  refine Radial.mixed (F := fun τ => anchored (anchored (G τ).u))
    (D := fun τ => anchored (G τ).u) (H := fun τ => value (G τ) w)
    (V := fun τ => gradient (G τ) w) isOpen_Ioo
    (fun u _ hy => double_time h hl hw hy u) ?_ ?_ ?_ (gradient_joint h hw) hx t
  · exact fun τ _ hy =>
      level_primitive_deriv (primitive_cont (h.readout τ).regular.smooth.continuousOn) hy
  · exact fun τ _ hy => value_deriv hw (h.valid τ) (h.readout τ).regular hy
  exact fun y hy => (continuous_const.mul (Trajectory.center_cont h hw)).sub
    (time_section (F := fun u => moment 1 (G u) w) (moment_joint h hw 1) hy)

theorem slope_time (hx : x ∈ openLevels) (t : ℝ) :
    HasDerivAt (fun τ => (G τ).u x)
      (diffusion (G t) w x - 2*(G t).mean w 0) t := by
  refine Radial.mixed (F := fun τ => anchored (G τ).u)
    (D := fun τ => (G τ).u) (H := fun τ => gradient (G τ) w)
    (V := fun τ y => diffusion (G τ) w y - 2*(G τ).mean w 0) isOpen_Ioo
    (fun u _ hy => primitive_time h hl hw hy u) ?_ ?_ ?_ ?_ hx t
  · exact fun τ _ hy => level_primitive_deriv (h.readout τ).regular.smooth.continuousOn hy
  · exact fun τ _ hy => gradient_deriv hw (h.valid τ) (h.readout τ).regular hy
  · exact fun _ hy => time_section (F := fun u => gradient (G u) w) (gradient_joint h hw) hy
  exact (diffusion_joint h hw).sub
    (continuous_const.mul ((Trajectory.center_cont h hw).comp continuous_fst)).continuousOn

theorem velocity_time (hs : s ∈ band) (hx : x ∈ openLevels) (t : ℝ) :
    HasDerivAt (fun τ => (G τ).vel s x)
      (diffusion (G t) w x - 2*observed (G t) w s) t :=
  ((slope_time h hl hw hx t).fun_add (shift_time h hl hw hs t)).congr_deriv
    (by unfold shiftRate; ring)

end Moving

end PeriodicFronts
