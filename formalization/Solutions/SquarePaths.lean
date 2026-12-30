module
public import Solutions.SquareResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two shifted paths and their pressure differences
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary

def pair (f g : Shape) (u v a t : ℝ) := path f u a t - path g v a t

theorem pair_eval (f g : Shape) (u v a t : ℝ) :
    pair f g u v a t = diff a (velocity f u (level t)) (velocity g v (level t)) := rfl

theorem pair_zero (f g : Shape) (u v a : ℝ) :
    pair f g u v a 0 = diff a (velocity f u sLow) (velocity g v sLow) := by
  rw [pair_eval,level_zero]

theorem pair_one (f g : Shape) (u v a : ℝ) :
    pair f g u v a 1 = diff a (velocity f u sHigh) (velocity g v sHigh) := by
  rw [pair_eval,level_one]

theorem pair_cont (hf : f.Valid d) (hg : g.Valid d)
    (hu : admissible f u) (hv : admissible g v) (a : ℝ) :
    ContinuousOn (pair f g u v a) (Icc 0 1) :=
  (path_cont hf hu a).sub (path_cont hg hv a)

theorem pair_action (hf : f.Valid d) (hg : g.Valid d)
    (hu : admissible f u) (hv : admissible g v) (hw : Speed w) (a : ℝ) :
    action w (pair f g u v a) = response f w a u - response g w a v := by
  unfold pair
  rw [action_sub hw (path_cont hf hu a) (path_cont hg hv a),
    action_path hf hw hu,action_path hg hw hv]

theorem forward_shift (g f : Shape) (m s y : ℝ) :
    velocity g (f.u y+m) s - f.vel s y = offset g f m s := by
  unfold Shape.vel offset velocity
  ring

theorem reverse_shift (g f : Shape) (m s y : ℝ) :
    f.vel s y - velocity g (f.u y+m) s = offset f g (-m) s := by
  unfold Shape.vel offset velocity
  ring

theorem clipped_eq (g f : Shape) (m s y : ℝ) :
    f.vel s y - max (velocity g (f.u y+m) s) (f.vel sLow y) = clipped f g m s := by
  have he (a b c : ℝ) : a-max b c = min (a-b) (a-c) := by
    rcases le_total b c with h|h
    · rw [max_eq_right h,min_eq_right (sub_le_sub_left h a)]
    rw [max_eq_left h,min_eq_left (sub_le_sub_left h a)]
  rw [he,reverse_shift]
  have hh : f.vel s y - f.vel sLow y = f.r s - f.r sLow := by unfold Shape.vel; ring
  rw [hh]
  rfl

theorem Upper.velocity (h : Upper g f m) (hs : s ∈ band) (y : ℝ) :
    f.vel s y ≤ Radial.velocity g (f.u y+m) s :=
  sub_nonneg.mp ((forward_shift g f m s y).symm ▸ h.offset_nn s hs)

theorem Upper.velocity_rev (h : Upper f g (-m)) (hs : s ∈ band) (y : ℝ) :
    Radial.velocity g (f.u y+m) s ≤ f.vel s y :=
  sub_nonneg.mp ((reverse_shift g f m s y).symm ▸ h.offset_nn s hs)

theorem mean_vanish (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels) :
    response f w (meanSq f w y) (f.u y) = 0 := by
  rw [response_actual hf hw hy,sub_self,mul_zero]

end Radial

end PeriodicFronts
