module
public import Solutions.MovingGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure evolution on the entire diffusion time line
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

/-- The actual nonlinear pressure evolves by the full linear operator at
the current shape, including the moving weighted time normalization. -/
theorem pressure_time (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => (G u).mean w x)
      (linear (G t) w ((G t).mean w) x) t := by
  have ht := (h.valid t).travel_pos hw
  have hd := (numerator_time h hl hw hx t).fun_div (travel_time hw h hl t) ht.ne'
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · exact (mul_div_cancel_right₀ _ ((h.valid u).travel_pos hw).ne').symm
  have hc := section_cont (F := fun u => observed (G u) w) (observed_joint h hw) (mem_univ t)
  rw [← quotient (h.valid t) hw (h.readout t).regular hx hc]
  field_simp

theorem pressure_reset (hx : x ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => (G u).mean w x)
      (Reset.factor (G t) w x * (Reset.sample (G t) w ((G t).mean w) x -
        Green.dual ((G t).mean w) x)) t := by
  rw [← generator (h.valid t) hw (regular hw (h.valid t) (h.readout t).regular) hx]
  exact pressure_time h hl hw hx t

theorem pressure_difference (hx : x ∈ levels) (hy : y ∈ levels) (t : ℝ) :
    HasDerivAt (fun u => (G u).mean w x - (G u).mean w y)
      (linear (G t) w ((G t).mean w) x - linear (G t) w ((G t).mean w) y) t :=
  (pressure_time h hl hw hx t).fun_sub (pressure_time h hl hw hy t)

theorem clock_time (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).j s)
      (2 * (G t).z s * (G t).P s ((G t).z s) * deriv ((G t).mean w) ((G t).z s)) t := by
  let z := (G t).z s
  have hz : z ∈ levels := (h.valid _).level hs
  have hb := B_pos (levels_open hz)
  have hv := (h.valid t).vel_pos hs hz
  have hc := (B_deriv z).comp t (crossing_time h hl hw hs t)
  have hi := hc.inv hb.ne'
  simp only [Shape.j,one_div]
  refine hi.congr_deriv ?_
  change -(-2*z*(B z*deriv ((G t).mean w) z / (G t).vel s z)) / B z ^ 2 =
    2*z*(1/(B z*(G t).vel s z))*deriv ((G t).mean w) z
  field_simp

end Moving

end PeriodicFronts
