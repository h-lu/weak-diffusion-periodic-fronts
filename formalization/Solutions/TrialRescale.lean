module
public import Solutions.TrialVanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized time for the motion of the observed shifts
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def path (G : ℝ → Shape) (t : ℝ) := G (rescaled t)

theorem scale_deriv (t : ℝ) : HasDerivAt rescaled (width^2/2) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (width^2)).div_const 2)

theorem scale_cont : Continuous rescaled := continuous_iff_continuousAt.mpr
  fun t => (scale_deriv t).continuousAt

variable (h : SampleLimit A W k M G) (hw : Speed w)
include h hw

theorem path_curve : Curve d w (path G) :=
  ⟨fun _ => h.valid _,hw,
    lift_plane (F := fun t => disp (G t)) (sample_curve h hw).shifts scale_cont.continuousOn,
    lift_plane (F := fun t s => w s * (G t).j s)
      (sample_curve h hw).density scale_cont.continuousOn⟩

theorem path_signal :
    ContinuousOn (fun u : ℝ × ℝ => signal (path G u.1) w u.2) (plane band) :=
  lift_plane (F := fun t => signal (G t) w) (sample_signal h hw) scale_cont.continuousOn

theorem disp_time (hl : floorS d < sLow) (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => disp (path G u) s) (-signal (path G t) w s) t := by
  have hd := ((shift_time h hl hw hs (rescaled t)).fun_sub
    (shift_time h hl hw low_band (rescaled t))).div_const width
  refine (hd.comp t (scale_deriv t)).congr_deriv ?_
  unfold shiftRate observed signal press path
  have hb := width_pos.ne'
  field_simp
  ring

end TrialFlow

end PeriodicFronts
