module
public import Solutions.MovingMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint regularity of the two spatial derivatives of the time equation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def value (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  B x * f.mean w 0 - moment 1 f w x

def gradient (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  moment 2 f w x * deriv f.u x - 2*x*f.mean w 0

/-- Minus the second spatial derivative of the first moment. -/
def diffusion (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  moment 2 f w x * deriv (deriv f.u) x - 2 * moment 3 f w x * (deriv f.u x)^2

theorem value_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) :
    HasDerivAt (value f w) (gradient f w x) x :=
  (((B_deriv x).mul_const _).fun_sub (first_deriv hw hf hr hx)).congr_deriv
    (by unfold gradient; ring)

theorem slope_twice (hr : RegularSlope f.u) (hx : x ∈ openLevels) :
    HasDerivAt (deriv f.u) (deriv (deriv f.u) x) x :=
  ((((hr.smooth.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).differentiableOn
    (by simp)) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

theorem gradient_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) :
    HasDerivAt (gradient f w) (diffusion f w x - 2*f.mean w 0) x :=
  (((second_deriv hw hf hr hx).mul (slope_twice hr hx)).fun_sub
    (((hasDerivAt_id' x).const_mul 2).mul_const _)).congr_deriv
      (by unfold diffusion; ring)

variable (h : SampleLimit A W k M G) (hw : Speed w)
include h

theorem curvature_joint :
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (G p.1).u) p.2) (plane openLevels) := by
  refine (h.smooth.jets 2).continuousOn.congr (fun p _ => ?_)
  change _ = SpaceJet.dx (1+1) (fun t => (G t).u) p.1 p.2
  rw [SpaceJet.dx_succ,SpaceJet.dx_one,SpaceJet.dx_one]

include hw

theorem gradient_joint :
    ContinuousOn (fun p : ℝ × ℝ => gradient (G p.1) w p.2) (plane openLevels) :=
  ((moment_joint h hw 2).mul (Trajectory.derivative_joint h)).sub
    ((continuous_const.mul continuous_snd).mul
      ((Trajectory.center_cont h hw).comp continuous_fst)).continuousOn

theorem diffusion_joint :
    ContinuousOn (fun p : ℝ × ℝ => diffusion (G p.1) w p.2) (plane openLevels) :=
  ((moment_joint h hw 2).mul (curvature_joint h)).sub
    ((continuousOn_const.mul (moment_joint h hw 3)).mul ((Trajectory.derivative_joint h).pow 2))

end Moving

end PeriodicFronts
