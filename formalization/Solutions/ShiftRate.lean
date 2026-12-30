module
public import Solutions.SquareRatio
public import Solutions.ShapeDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conversion of position error to a one-sided derivative inequality at a crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

namespace Base
variable (h : Base d w f)
include h

theorem rate_nonneg : 0 ≤ growth f w := h.constants.coeff.1

theorem rate_upper : growth f w ≤ 72/100 := h.constants.coeff.2

/-- In this estimate x is the smaller of the two crossings. -/
theorem spread (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hyz : y ≤ f.z sLow)
    (ha : 0 ≤ a) (he : f.vel sLow x * (y-x) ≤ a * f.z sLow) :
    Cubic.width * (1/B y - 1/B x) ≤ growth f w * a := by
  let Z := f.z sLow
  let c := f.mean w 0
  let q := 1-55/100*scale f w
  have hz : Z ∈ levels := h.level_low
  have hc : 0 < c := h.mean_pos
  have hq : 0 < q := h.constants.denom
  have hb := B_pos (levels_open hx)
  have hd := B_pos (levels_open hy)
  have hh : q ≤ c * B x * f.vel sLow x := h.vel_lower hx
  have hi : q*(y-x) ≤ c*B x*(a*Z) := by
    have hu := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy)
    have hv := mul_le_mul_of_nonneg_left he (mul_pos hc hb).le
    dsimp only [Z]
    linarith only [hu,hv]
  have hem : q*((y^2-x^2)/B x) ≤ 2*Z^2*c*a := by
    rw [← mul_div_assoc,div_le_iff₀ hb]
    have he' : y+x ≤ 2*Z := by linarith only [hxy,show y ≤ Z from hyz]
    linarith only [mul_le_mul_of_nonneg_left hi hz.1,
      mul_le_mul_of_nonneg_left he' (mul_nonneg hq.le (sub_nonneg.mpr hxy))]
  have hlen : Cubic.width/B y ≤ length f :=
    div_le_div_of_nonneg_left Cubic.width_pos.le (B_pos (levels_open hz))
      (B_anti hy hz hyz)
  have hp : 0 ≤ q*((y^2-x^2)/B x) := mul_nonneg hq.le
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 hxy 2)) hb.le)
  have hu := mul_le_mul hlen hem hp (length_pos h.valid).le
  have hid : Cubic.width*(1/B y-1/B x) =
      Cubic.width/B y * ((y^2-x^2)/B x) := by
    field_simp
    unfold B
    ring
  rw [hid]
  change _ ≤ (2*Z^2*(c*length f/q))*a
  conv_rhs => rw [← mul_div_assoc,div_mul_eq_mul_div]
  rw [le_div_iff₀ hq]
  linarith only [hu]

end Base

open Stationary

/-- g minus f has an upper bound m for the mean position difference.
The translation is tested at both active points. -/
structure Upper (g f : Shape) (m : ℝ) : Prop where
  offset_nn : ∀ s ∈ band, 0 ≤ offset g f m s
  pos : ∀ s ∈ band, ∀ z, z = g.z s ∨ z = f.z s →
    g.positionAt s z ≤ f.positionAt s z + offset g f m s * z

theorem offset_symm (g f : Shape) (m s : ℝ) :
    offset f g (-m) s = -offset g f m s := by unfold offset; ring

theorem offset_forward (g f : Shape) (m s t : ℝ) :
    offset g f m t = offset g f m s + (g.r t-g.r s) - (f.r t-f.r s) := by
  unfold offset
  ring

end Radial

end PeriodicFronts
