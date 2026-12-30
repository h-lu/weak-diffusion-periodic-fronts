module
public import Solutions.RadialMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Space differentiation of the averaged reciprocal velocity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

theorem slope_diff (hr : RegularSlope f.u) (hy : y ∈ openLevels) :
    HasDerivAt f.u (deriv f.u y) y :=
  ((hr.smooth.differentiableOn (by simp) y hy).differentiableAt
    (isOpen_Ioo.mem_nhds hy)).hasDerivAt

theorem slope_deriv_cont (hr : RegularSlope f.u) :
    ContinuousOn (deriv f.u) openLevels :=
  (hr.smooth.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).continuousOn

theorem flux_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hy : y ∈ radii) :
    HasDerivAt (flux f w) (-(meanSq f w y * deriv f.u y)) y := by
  let F := fun x s => w s * f.j s * (1/f.vel s x)
  let D := fun x s => (-deriv f.u x) * (w s * f.j s * powerAt f x s)
  have hc (x : ℝ) (hx : x ∈ radii) : ContinuousOn (F x) band :=
    (hf.travel_cont hw).mul (continuousOn_const.div (vel_band hf x)
      (fun _ hs => (hf.vel_pos hs (inc hx)).ne'))
  have hu : ContinuousOn (fun p : ℝ × ℝ => f.vel p.2 p.1) (radii ×ˢ band) :=
    (hr.smooth.continuousOn.comp (s := radii ×ˢ band) continuous_fst.continuousOn
      (fun _ hp => levels_open (inc hp.1))).add
      (hf.r_cont.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hd : ContinuousOn (Function.uncurry D) (radii ×ˢ band) := by
    have hv : ContinuousOn (fun p : ℝ × ℝ => deriv f.u p.1) (radii ×ˢ band) :=
      (slope_deriv_cont hr).comp continuous_fst.continuousOn
        (fun _ hp => levels_open (inc hp.1))
    have hj : ContinuousOn (fun p : ℝ × ℝ => w p.2 * f.j p.2) (radii ×ˢ band) :=
      (hf.travel_cont hw).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact hv.neg.mul (hj.mul (continuousOn_const.div (hu.pow 2)
      (fun _ hp => (sq_pos_of_pos (hf.vel_pos hp.2 (inc hp.1))).ne')))
  have he (x : ℝ) (hx : x ∈ radii) (s : ℝ) (hs : s ∈ band) :
      HasDerivAt (fun z => F z s) (D x s) x := by
    have hv : HasDerivAt (f.vel s) (deriv f.u x) x :=
      (slope_diff hr (levels_open (inc hx))).add_const _
    unfold F D powerAt sqInv
    simp only [one_div]
    exact ((hv.inv (hf.vel_pos hs (inc hx)).ne').const_mul _).congr_deriv (by ring)
  refine ((average_deriv isOpen_Ioo isCompact_Icc hy hc hd he).div_const (f.travel w)).congr_deriv ?_
  have ht := hf.travel_pos hw
  unfold D
  rw [integral_const_mul]
  change -deriv f.u y * total f w (powerAt f y) / f.travel w = _
  rw [total_power hf hw (inc hy)]
  field_simp

def rhs (f : Shape) (w : ℝ → ℝ) (y : ℝ) := B y * f.mean w 0 - flux f w y

theorem rhs_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hy : y ∈ radii) :
    HasDerivAt (rhs f w) (meanSq f w y * deriv f.u y - 2*y*f.mean w 0) y :=
  (((B_deriv y).mul_const _).fun_sub (flux_deriv hw hf hr hy)).congr_deriv (by ring)

theorem stationary_deriv (h : Base d w f) (hr : RegularSlope f.u) (hy : y ∈ radii) :
    meanSq f w y * deriv f.u y = 2*y*f.mean w 0 := by
  apply sub_eq_zero.mp
  refine (rhs_deriv h.speed h.valid hr hy).unique ?_
  apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
  rw [rhs,flux_eq h.speed h.valid (inc hx),h.anchor.constant h.low h.speed (inc hx),sub_self]

end Radial

end PeriodicFronts
