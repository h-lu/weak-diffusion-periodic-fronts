module
public import Solutions.TrialLocalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial derivative of the fixed-width action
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

def cutDiff (f : Shape) (w : ℝ → ℝ) (p y l : ℝ) :=
  cutWeight l y * (velocity f w y p - low f y)

theorem prior_deriv {U : ℝ → ℝ} (hc : ContinuousOn U levels) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Green.prior U) (U y) y := by
  refine (primitive_deriv hc hy).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
  rw [Green.prior,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le hx.1.le]

theorem cut_tail (hf : f.Valid d) (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) :
    actualPart f l y = (∫ x in levels, cut (low f) l x) - Green.prior (cut (low f) l) y := by
  rw [actualPart,Green.prior,levels,ico_split hy.1 hy.2 (cut_actual_int hf hl),add_sub_cancel_left]

theorem cut_space (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) (hy : y ∈ Ioo (0:ℝ) 1)
    (hl : 0 < l) :
    HasDerivAt (fun x => cutValue d f w p x l) (cutDiff f w p y l) y := by
  have h₁ : ContinuousOn (cut (fun x => velocity f w x p) l) levels :=
    (cutWeight_cont l).continuousOn.mul (vel_cont hf hw hp)
  have h₂ : ContinuousOn (cut (low f) l) levels :=
    (cutWeight_cont l).continuousOn.mul (low_cont hf)
  have ht : HasDerivAt (actualPart f l) (-(cut (low f) l y)) y := by
    refine ((prior_deriv h₂ hy).const_sub (∫ x in levels, cut (low f) l x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact cut_tail hf hl (Ioo_subset_Icc_self hx)
  refine ((((prior_deriv h₁ hy).fun_add ht).sub_const (scaledMass d)).sub_const
    (gap d/(2*l))).congr_deriv ?_
  rw [cut,cut,cutDiff,mul_sub,sub_eq_add_neg]

theorem cutDiff_cont (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) :
    ContinuousOn (Function.uncurry (cutDiff f w p))
      (Ioo (0:ℝ) 1 ×ˢ Ioc 0 (capLength d)) := by
  let S := Ioo (0:ℝ) 1 ×ˢ Ioc 0 (capLength d)
  have h₁ : ContinuousOn (fun e : ℝ × ℝ => cutWeight e.2 e.1) S :=
    continuousOn_const.inf ((continuousOn_const.sub continuous_fst.continuousOn).div
      continuous_snd.continuousOn fun _ he => he.2.1.ne')
  exact h₁.mul (((vel_cont hf hw hp).sub (low_cont hf)).comp
    continuous_fst.continuousOn fun _ he => Ioo_subset_Ico_self he.1)

end TrialFlow

end PeriodicFronts
