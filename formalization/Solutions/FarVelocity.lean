module
public import Solutions.FarAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Improved stationary slope lower bound and relative displacement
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

theorem tangent (hy : y ∈ levels) (hs : s ∈ band) :
    (f.mean w 0)^2*B y*rest f s + (2*f.mean w 0 - (f.mean w 0)^2*B y*f.vel sHigh y)
      ≤ f.P s y := by
  have hv := (h.valid.frozen_at hs).1 _ hy
  rw [Shape.P,le_div_iff₀ hv,rest,Shape.vel]
  linarith only [sq_nonneg (f.mean w 0*B y*(f.u y+f.r s)-1)]

theorem average_lower (hy : y ∈ levels) :
    1 ≤ f.mean w 0 * B y * (f.vel sLow y + 55/100 * span f) := by
  let c := f.mean w 0
  have hc : 0 < c := h.mean_pos
  have hb := B_pos (levels_open hy)
  have ht := h.valid.travel_pos h.speed
  have hi := total_le h.valid h.speed
    (F := fun s => c^2*B y*rest f s + (2*c-c^2*B y*f.vel sHigh y))
    ((continuousOn_const.mul (rest_cont h.valid)).add continuousOn_const)
    (h.valid.P_cont hy) (fun _ hs => h.tangent hy hs)
  rw [total_shift h.valid h.speed (rest_cont h.valid)] at hi
  have he : total f w (fun s => f.P s y) = f.travel w * c := by
    rw [total,← h.valid.mean_mul h.speed,h.anchor.constant h.low h.speed hy]
  rw [he] at hi
  have hv : f.vel sHigh y = f.vel sLow y + span f := by unfold Shape.vel span; ring
  rw [hv] at hi
  change 1 ≤ c * B y * _
  apply le_of_mul_le_mul_left _ (mul_pos ht hc)
  linarith only [hi,mul_le_mul_of_nonneg_left h.rest_lower
    (mul_pos (sq_pos_of_pos hc) hb).le]

theorem vel_lower (hy : y ∈ levels) :
    1 - 55/100 * scale f w ≤ f.mean w 0 * B y * f.vel sLow y := by
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul (B_le_one y) (span_le h.valid)
    (span_pos h.valid).le zero_le_one) h.mean_pos.le
  unfold scale
  linarith only [h.average_lower hy,hi]

theorem vel_ratio (hy : y ∈ levels) :
    span f ≤ cap (scale f w) * f.vel sLow y := by
  have hc := h.mean_pos
  have hd := h.constants.denom
  have hb := B_pos (levels_open hy)
  have hl := length_pos h.valid
  apply (span_le h.valid).trans
  rw [cap,div_mul_eq_mul_div,le_div_iff₀ hd]
  have hv := h.valid.vel_pos low_band hy
  have he := mul_le_mul_of_nonneg_right (B_le_one y) (mul_pos hc hv).le
  have hi : 1-55/100*scale f w ≤ f.mean w 0*f.vel sLow y := by
    linarith only [h.vel_lower hy,he]
  conv_rhs => rw [scale]
  linarith only [mul_le_mul_of_nonneg_left hi hl.le]

/-- A comparison of inverse positions only needs a lower bound at the
smaller endpoint, by monotonicity of the inverse derivative. -/
theorem integral_lower (hs : s ∈ band) (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    f.vel sLow x * (y-x) ≤ f.positionAt s y - f.positionAt s x := by
  let F := fun t => shapePosition f.evenSlope (f.r s) t - f.vel sLow x*t
  have hu : Icc x y ⊆ levels := fun _ ht => ⟨hx.1.trans ht.1,ht.2.trans_lt hy.2⟩
  have hd {t : ℝ} (ht : t ∈ levels) : HasDerivAt F (f.vel s t - f.vel sLow x) t := by
    have he := shapePosition_deriv h.valid.slope_cont (f.r s) (levels_open ht)
    rw [f.evenSlope_eq ht] at he
    exact (he.fun_sub ((hasDerivAt_id' t).const_mul _)).congr_deriv (by rw [mul_one]; rfl)
  have hm : MonotoneOn F (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ ht => (hd (hu ht)).continuousAt.continuousWithinAt)
      (fun _ ht => (hd (hu (interior_subset ht))).differentiableAt.differentiableWithinAt)
    intro t ht
    have he := interior_subset ht
    rw [(hd (hu he)).deriv]
    exact sub_nonneg.mpr (add_le_add (h.valid.1.2.1 hx (hu he) he.1)
      (h.valid.r_strict.monotoneOn low_band hs hs.1))
  have hi := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  unfold F at hi
  rw [Shape.positionAt,h.valid.position s hy,h.valid.position s hx]
  linarith only [hi]

end Base

end Radial

end PeriodicFronts
