module
public import Solutions.TrialPartTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Observed inverse positions in pressure units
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

def dev (f : Shape) (w : ℝ → ℝ) (x : ℝ) := press f w x - press f w (f.z sLow)

def priorRate (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  x * dev f w x - B x * deriv (press f w) x / 2

def afterRate (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  B x * dev f w x / 2 - (1-x)*priorRate f w x

theorem prior_low (hr : Readout d k M f) (hx : x ∈ levels) :
    Green.prior (low f) x = shapePosition f.u (f.r sLow) x / width := by
  simp only [Green.prior,low,integral_div]
  exact congrArg (· / width) (Reading.frozen_eq hr.regular (a := f.r) (s := sLow) rfl hx)

theorem press_grad (hf : f.Valid d) (hr : RegularSlope f.u) (hw : Speed w) (hx : x ∈ levels) :
    B x * deriv (press f w) x =
      width * (2*x*f.mean w x - Moving.moment 2 f w x * deriv f.u x) := by
  have hd : HasDerivAt (press f w) (width * deriv (f.mean w) x) x :=
    (pressure_diff hw hf hr (levels_open hx)).const_mul width
  rw [hd.deriv,mul_left_comm,pressure_id hw hf hr (levels_open hx)]

theorem priorRate_eq (hf : f.Valid d) (hr : RegularSlope f.u) (hw : Speed w)
    (hx : x ∈ levels) :
    priorRate f w x = (gradient f w x + shiftRate f w sLow * x) * width / 2 := by
  rw [priorRate,press_grad hf hr hw hx]
  unfold dev gradient shiftRate observed press
  ring

theorem prior_time (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
    (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => Green.prior (low (path G u)) x) (priorRate (path G t) w x) t := by
  have hd := ((Moving.primitive_time h hl hw (levels_open hx) (rescaled t)).fun_add
    ((shift_time h hl hw low_band (rescaled t)).mul_const x)).div_const width
  refine ((hd.comp t (scale_deriv t)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => prior_low (h.readout (rescaled u)) hx)).congr_deriv ?_
  rw [path,priorRate_eq (h.valid _) (h.readout _).regular hw hx]
  have hb := width_pos.ne'
  field_simp

end TrialFlow

end PeriodicFronts
