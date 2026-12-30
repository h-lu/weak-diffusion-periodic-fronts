module
public import Solutions.TrialPriorTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time derivative of the observed weighted tail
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

theorem after_low (hr : Readout d k M f) (hx : x ∈ levels) :
    Green.after (low f) x =
      B x * ((f.M x + f.r sLow) / width) / 2 - (1-x)*Green.prior (low f) x := by
  have he := Entire.read_value hr low_band hx
  rw [Green.value,Green.prior,Green.after] at he
  simp only [Green.after,Green.prior,low,← mul_div_assoc,integral_div]
  have hb := width_pos
  field_simp
  linarith only [he]

theorem afterRate_eq (f : Shape) (w : ℝ → ℝ) (x : ℝ) :
    afterRate f w x = (1-x) * (B x * deriv (press f w) x + (1-x)*dev f w x) / 2 := by
  unfold afterRate priorRate B
  ring

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
include h hl hw

theorem potential_time (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => ((path G u).M x + (path G u).r sLow) / width)
      (dev (path G t) w x) t := by
  have hd := (((h.averaged hl hw (rescaled t)).2.2 x hx).2.fun_add
    (shift_time h hl hw low_band (rescaled t))).div_const width
  refine (hd.comp t (scale_deriv t)).congr_deriv ?_
  unfold shiftRate observed dev press path
  have hb := width_pos.ne'
  field_simp
  ring

theorem after_time (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => Green.after (low (path G u)) x) (afterRate (path G t) w x) t :=
  ((((potential_time h hl hw hx t).const_mul (B x)).div_const 2).fun_sub
    ((prior_time h hl hw hx t).const_mul (1-x))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => after_low (h.readout (rescaled u)) hx)

end TrialFlow

end PeriodicFronts
