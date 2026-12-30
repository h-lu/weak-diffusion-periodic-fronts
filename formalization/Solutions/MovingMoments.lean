module
public import Solutions.MovingShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial differentiation of weighted reciprocal moments
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem reciprocal_deriv {F : ℝ → ℝ} (h : HasDerivAt F a x) (hp : 0 < F x) (n : ℕ) :
    HasDerivAt (fun y => 1 / F y ^ (n+1))
      ((-↑(n+1 : ℕ)*a) * (1 / F x ^ (n+2))) x := by
  have hd := ((h.pow (n+1)).inv (pow_pos hp _).ne')
  simp only [Pi.pow_apply,Nat.add_sub_cancel] at hd
  simp only [one_div]
  refine hd.congr_deriv ?_
  rw [show n+2 = (n+1)+1 by rfl,pow_succ (F x) (n+1),pow_succ (F x) n]
  have := pow_pos hp n
  field_simp
  <;> ring

theorem moment_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) (n : ℕ) :
    HasDerivAt (moment (n+1) f w)
      ((-↑(n+1 : ℕ)*deriv f.u x) * moment (n+2) f w x) x := by
  let F := fun (m : ℕ) (x s : ℝ) => w s * f.j s * (1 / f.vel s x ^ m)
  let D := fun x s => (-↑(n+1 : ℕ)*deriv f.u x) * F (n+2) x s
  have hu : ContinuousOn (fun p : ℝ × ℝ => f.vel p.2 p.1) (openLevels ×ˢ band) :=
    (hr.smooth.continuousOn.comp (s := openLevels ×ˢ band) continuous_fst.continuousOn (fun _ hp => hp.1)).add
      (hf.r_cont.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hc (m : ℕ) : ContinuousOn (Function.uncurry (F m)) (openLevels ×ˢ band) := by
    have hj : ContinuousOn (fun p : ℝ × ℝ => w p.2 * f.j p.2) (openLevels ×ˢ band) :=
      (hf.travel_cont hw).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact hj.mul (continuousOn_const.div (hu.pow m)
      (fun _ hp => (pow_pos (pos hf hr hp.2 hp.1) m).ne'))
  have hd : ContinuousOn (Function.uncurry D) (openLevels ×ˢ band) :=
    (continuousOn_const.mul ((slope_deriv_cont hr).comp (s := openLevels ×ˢ band)
      continuous_fst.continuousOn (fun _ hp => hp.1))).mul (hc (n+2))
  have he (y : ℝ) (hy : y ∈ openLevels) (s : ℝ) (hs : s ∈ band) :
      HasDerivAt (fun x => F (n+1) x s) (D y s) y := by
    have hv : HasDerivAt (f.vel s) (deriv f.u y) y := (slope_diff hr hy).add_const _
    refine ((reciprocal_deriv hv (pos hf hr hs hy) n).const_mul (w s * f.j s)).congr_deriv ?_
    unfold D F
    ring
  refine ((Radial.average_deriv (F := F (n+1)) isOpen_Ioo isCompact_Icc hx (fun y hy =>
    section_cont (hc (n+1)) hy) hd he).div_const (f.travel w)).congr_deriv ?_
  unfold D
  rw [integral_const_mul,mul_div_assoc]
  rfl

theorem first_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) :
    HasDerivAt (moment 1 f w) (-(moment 2 f w x * deriv f.u x)) x :=
  (moment_deriv hw hf hr hx 0).congr_deriv (by push_cast; ring)

theorem second_deriv (hw : Speed w) (hf : f.Valid d) (hr : RegularSlope f.u)
    (hx : x ∈ openLevels) :
    HasDerivAt (moment 2 f w) ((-2*deriv f.u x) * moment 3 f w x) x :=
  (moment_deriv hw hf hr hx 1).congr_deriv (by push_cast; ring)

end Moving

end PeriodicFronts
