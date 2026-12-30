module
public import Solutions.MovingVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the unnormalized pressure integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def logPrimitive (f : Shape) (x s : ℝ) := 1/B x * log (f.vel s x)

def logRate (f : Shape) (w : ℝ → ℝ) (x s : ℝ) :=
  diffusion f w x * f.P s x - 2 * (f.P s x * observed f w s)

theorem numerator (hw : Speed w) (hf : f.Valid d) (hx : x ∈ levels) :
    f.mean w x * f.travel w = -form w (logPrimitive f x) := by
  have hb := B_pos (levels_open hx)
  unfold logPrimitive
  rw [form_scale,← mul_neg,← log_form hw hf hx,first hw hf hx]
  field_simp

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
include h

theorem pressure_joint (hx : x ∈ levels) :
    ContinuousOn (fun p : ℝ × ℝ => (G p.1).P p.2 x) (plane band) := by
  have hu := time_section (F := fun t => (G t).u) (Trajectory.slope_joint h) (levels_open hx)
  have hv : ContinuousOn (fun p : ℝ × ℝ => (G p.1).vel p.2 x) (plane band) :=
    (hu.comp continuous_fst).continuousOn.add (Trajectory.observation h).fst
  exact continuousOn_const.div (continuousOn_const.mul hv) fun _ hp =>
    (mul_pos (B_pos (levels_open hx)) ((h.valid _).vel_pos hp.2 hx)).ne'

include hw

theorem logRate_joint (hx : x ∈ levels) :
    ContinuousOn (fun p : ℝ × ℝ => logRate (G p.1) w x p.2) (plane band) := by
  have hh := time_section (F := fun t => diffusion (G t) w)
    (diffusion_joint h hw) (levels_open hx)
  exact (((hh.comp continuous_fst).continuousOn).mul (pressure_joint h hx)).sub
    (continuousOn_const.mul ((pressure_joint h hx).mul (observed_joint h hw)))

include hl

theorem log_time (hx : x ∈ levels) (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => logPrimitive (G u) x s) (logRate (G t) w x s) t := by
  have hv := (h.valid t).vel_pos hs hx
  refine (((velocity_time h hl hw hs (levels_open hx) t).log hv.ne').const_mul
    (1 / B x)).congr_deriv ?_
  rw [logRate,show (G t).P s x = 1/(B x*(G t).vel s x) from rfl]
  have hb := B_pos (levels_open hx)
  field_simp
  <;> ring

theorem numerator_time (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => (G u).mean w x * (G u).travel w) (-form w (logRate (G t) w x)) t := by
  have hc (u : ℝ) : ContinuousOn (logPrimitive (G u) x) band :=
    continuousOn_const.mul ((vel_band (h.valid u) x).log
      (fun _ hs => ((h.valid u).vel_pos hs hx).ne'))
  have ht := form_time hw hc (D := fun u => logRate (G u) w x)
    (logRate_joint h hw hx) (fun u _ hs => log_time h hl hw hx hs u) t
  exact ht.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun u => numerator hw (h.valid u) hx)

end Moving

end PeriodicFronts
