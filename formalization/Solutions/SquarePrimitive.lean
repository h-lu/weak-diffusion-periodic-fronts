module
public import Solutions.FarSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact secants and integrals for the moving square response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def primitive (a x : ℝ) := -(1/x) - a*x
def sec (a x y : ℝ) := 1/(x*y) - a
def velocity (f : Shape) (m s : ℝ) := m + f.r s

theorem primitive_diff (a : ℝ) (hx : 0 < x) (hy : 0 < y) :
    primitive a y - primitive a x = (y-x)*sec a x y := by
  unfold primitive sec
  field_simp
  ring

theorem primitive_rate (a : ℝ) (hx : 0 < x) :
    HasDerivAt (primitive a) (sqInv x - a) x := by
  refine ((((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.ne').neg).fun_sub
      ((hasDerivAt_id' x).const_mul a)).congr_deriv ?_
  unfold sqInv
  ring

theorem sec_bounds (a : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    sqInv y - a ≤ sec a x y ∧ sec a x y ≤ sqInv x - a := by
  have hy := hx.trans_le hxy
  constructor
  · exact sub_le_sub (one_div_le_one_div_of_le (mul_pos hx hy)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hxy hy.le)) le_rfl
  exact sub_le_sub (one_div_le_one_div_of_le (sq_pos_of_pos hx)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hxy hx.le)) le_rfl

theorem vel_cont (hf : f.Valid d) (m : ℝ) : ContinuousOn (velocity f m) band :=
  continuousOn_const.add hf.r_cont

theorem prim_cont (hf : f.Valid d) (a : ℝ) (hp : 0 < velocity f m sLow) :
    ContinuousOn (fun s => primitive a (velocity f m s)) band := by
  have he := vel_cont hf m
  have hv : ∀ s ∈ band, velocity f m s ≠ 0 := fun _ hs =>
    (hp.trans_le (add_le_add le_rfl (hf.r_strict.monotoneOn low_band hs hs.1))).ne'
  exact ((continuousOn_const.div he hv).neg).sub (continuousOn_const.mul he)

theorem prim_deriv (hf : f.Valid d) (a : ℝ) (hs : s ∈ Ioo sLow sHigh)
    (hp : 0 < velocity f m s) :
    HasDerivAt (fun t => primitive a (velocity f m t))
      (f.j s * (sqInv (velocity f m s)-a)) s :=
  ((primitive_rate a hp).comp s ((hf.shift_rate hs).const_add m)).congr_deriv (mul_comm _ _)

theorem unweighted (hf : f.Valid d) (a : ℝ) (hy : y ∈ levels) :
    (∫ s in band, f.j s * (powerAt f y s - a)) =
      span f * sec a (f.vel sLow y) (f.vel sHigh y) := by
  have he := band_primitive (F := fun s => primitive a (f.vel s y))
    (G := fun s => f.j s * (powerAt f y s - a))
    (prim_cont (m := f.u y) hf a (hf.vel_pos low_band hy))
    (hf.j_cont.mul ((power_band hf hy).sub continuousOn_const))
    (fun _ hs => prim_deriv (m := f.u y) hf a hs (hf.vel_pos (Ioo_subset_Icc_self hs) hy))
  rw [he,primitive_diff a (hf.vel_pos low_band hy) (hf.vel_pos high_band hy)]
  congr 1
  unfold Shape.vel span
  ring

theorem edge_formula (hx : 0 < x) (hy : x < y) :
    sqInv x - sqInv y = (2+(y-x)/x)*sec (sqInv y) x y := by
  have hv := hx.trans hy
  unfold sqInv sec
  field_simp
  ring

end Radial

end PeriodicFronts
