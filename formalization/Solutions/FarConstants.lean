module
public import Solutions.FarExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint bounds for the pressure endpoint ratio and displacement growth
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

def cap (m : ℝ) := m / (1 - 55/100*m)
def rate (z r : ℝ) := 2*z^2*r
def factor (r : ℝ) := 111/100*(2+r) - 1

/-- Two simultaneous scale estimates at the lower stationary crossing. -/
structure Scale (z m : ℝ) : Prop where
  level : z ∈ levels
  pos : 0 < m
  linear : m*(1+z) ≤ 84/100
  quadratic : m*(1+z)^2 ≤ 12/10

private theorem product_small (hz : z ∈ Icc (0:ℝ) (4/10)) :
    (122/100*(538/1000+z) + 111/100*(84/100)) *
      ((538/1000+z)+3*z^2*(84/100)) ≤ 7/2*(538/1000+z)^2 := by
  have hl : 0 ≤ 3.0744*z+2.9534352 := by linarith only [hz.1]
  linarith only [hz.1,mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) hl]

private theorem product_large (hz : z ∈ Icc (4/10:ℝ) 1) :
    (122/100*(34/100+2*z+z^2) + 111/100*(12/10)) *
      ((34/100+2*z+z^2)+3*z^2*(12/10)) ≤ 7/2*(34/100+2*z+z^2)^2 := by
  have hl : 0 ≤ 2.112*z^2+2.6208*z-0.2256 := by linarith only [hz.1,sq_nonneg z]
  linarith only [hz.1,mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.1)
    (sub_nonneg.mpr hz.2)) hl]

private theorem product (hr : 0 < r) (hb : 0 < b) (hu : r*b ≤ a)
    (hp : (122/100*b + 111/100*a)*(b+3*z^2*a) ≤ 7/2*b^2) :
    factor r * (1+3/2*rate z r) ≤ 7/2 := by
  have ha := (mul_pos hr hb).trans_le hu
  have h₁ : factor r * b ≤ 122/100*b + 111/100*a := by
    unfold factor
    linarith only [hu]
  have h₂ : (1+3/2*rate z r) * b ≤ b+3*z^2*a := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg z)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  have h₃ := mul_le_mul h₁ h₂ (by unfold rate; positivity) (by positivity)
  linarith only [h₃,hp]

namespace Scale
variable (h : Scale z m)
include h

theorem bound : m ≤ 84/100 := by linarith only [h.linear,mul_nonneg h.pos.le h.level.1]

theorem denom : 0 < 1 - 55/100*m := by linarith only [h.bound]

theorem cap_pos : 0 < cap m := div_pos h.pos h.denom

theorem cap_linear : cap m * (538/1000+z) ≤ 84/100 := by
  rw [cap,div_mul_eq_mul_div,div_le_iff₀ h.denom]
  linarith only [h.linear]

theorem cap_quadratic : cap m * (34/100+2*z+z^2) ≤ 12/10 := by
  rw [cap,div_mul_eq_mul_div,div_le_iff₀ h.denom]
  linarith only [h.quadratic]

theorem pressure : factor (cap m) ≤ 3 := by
  unfold factor
  linarith only [h.cap_linear,mul_nonneg h.cap_pos.le h.level.1]

theorem coeff : rate z (cap m) ∈ Icc (0:ℝ) (72/100) := by
  have hz := h.level
  have hl := mul_nonneg (sub_nonneg.mpr hz.2.le) hz.1
  have hq : 2*z^2 ≤ 6/10*(34/100+2*z+z^2) := by
    linarith only [hl,hz.2]
  unfold rate
  exact ⟨mul_nonneg (by positivity) h.cap_pos.le,
    by linarith only [h.cap_quadratic,mul_le_mul_of_nonneg_right hq h.cap_pos.le]⟩

theorem combined : factor (cap m) * exp (rate z (cap m)) ≤ 7/2 := by
  have hp : 0 ≤ factor (cap m) := by unfold factor; linarith only [h.cap_pos]
  refine (mul_le_mul_of_nonneg_left (exp_affine h.coeff) hp).trans ?_
  rcases le_total z (4/10) with hz|hz
  · exact product h.cap_pos (by linarith only [h.level.1]) h.cap_linear
      (product_small ⟨h.level.1,hz⟩)
  exact product h.cap_pos (by linarith only [hz,sq_nonneg z]) h.cap_quadratic
    (product_large ⟨hz,h.level.2.le⟩)

end Scale

end Radial

end PeriodicFronts
