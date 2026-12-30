module
public import Solutions.TrialLinkEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior dissipation from an exact spatial derivative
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

def interiorAction (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  linkIntegral d f w y + y * dev f w y ^ 2 / 2

def interiorDiff (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  restSpeed d f w (press f w) y - firstRow d f w y + (trial d f w).inside y / 2

theorem interior_zero (d : ℝ) (f : Shape) (w : ℝ → ℝ) :
    interiorAction d f w 0 = linkIntegral d f w 0 := by simp [interiorAction]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem interior_end : interiorAction d f w (f.z sLow) = (trial d f w).second := by
  simp [interiorAction,dev,link_end hn hf hw]

theorem interior_cont : ContinuousOn (interiorAction d f w) (Icc 0 (f.z sLow)) := by
  have hc : ContinuousOn (dev f w) levels := (press_cont hf hw).sub continuousOn_const
  exact ((linkIntegral_cont hn hf hw).add
    ((continuousOn_id.mul (hc.pow 2)).div_const _)).mono (short_closed (hf.level low_band))

theorem interior_deriv (hr : Regular f w) (hy : y ∈ Ioo 0 (f.z sLow)) :
    HasDerivAt (interiorAction d f w) (interiorDiff d f w y) y := by
  have hm := Ioo_subset_Icc_self hy
  have hx : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans (hf.level low_band).2⟩
  have hp := press_pos hf hw (Ioo_subset_Ico_self hx)
  have hd : HasDerivAt (dev f w) (deriv (press f w) y) y :=
    (hr.pressure_at hx).sub_const _
  refine ((linkIntegral_deriv hn hf hw hr hx).fun_add
    (((hasDerivAt_id' y).fun_mul (hd.pow 2)).div_const 2)).congr_deriv ?_
  rw [Pi.pow_apply,interiorDiff,restSpeed,restRate,optRate_one hf hw hp,optRate_inner hn hf hw hp hm,
    priorRate,link]
  rw [show (trial d f w).inside y = B y * deriv (press f w) y ^ 2 + dev f w y ^ 2 from rfl]
  ring

end TrialFlow

end PeriodicFronts
