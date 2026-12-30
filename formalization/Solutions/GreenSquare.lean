module
public import Solutions.GreenDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The square of a past slice belongs to the Green representation domain
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

namespace Slice
variable (hs : Slice h g C)
include hs

theorem height_sq (hx : x ∈ levels) : h x ^ 2 ≤ 121*C^2*size x^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (hs.height hx) 2
  rw [sq_abs] at he
  exact he.trans_eq (by ring)

theorem gradient_sq (hx : x ∈ levels) :
    (B x*deriv h x)^2 ≤ 900*C^2*size x^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (hs.gradient hx) 2
  rw [sq_abs] at he
  exact he.trans_eq (by ring)

theorem flux_square_le (hx : x ∈ levels) :
    |flux (square h) x| ≤ 902*C^2*size x^2 := by
  rw [hs.regular.flux_square hx]
  refine (abs_add_le _ _).trans ?_
  have he := mul_le_mul (hs.height hx) (hs.gradient hx)
    (abs_nonneg _) ((abs_nonneg _).trans (hs.height hx))
  have h₁ : |-2*x*h x^2| ≤ 2*h x^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (h x)),abs_mul,abs_neg,
      abs_of_nonneg hx.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by norm_num : (0:ℝ) ≤ 2) hx.2.le) (sq_nonneg _)
  rw [abs_mul (2*h x),abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₁,he,hs.height_sq hx]

theorem dual_square_le (hx : x ∈ levels) :
    (1-x)*|dual (square h) x| ≤ 1043*C^2*size x^2 := by
  have hp := sub_pos.mpr hx.2
  have hb := B_pos (levels_open hx)
  have hu := mul_le_mul (hs.height hx) (hs.dual_bound hx)
    (mul_nonneg hp.le (abs_nonneg _)) ((abs_nonneg _).trans (hs.height hx))
  have hv : (1-x)*h x^2 ≤ h x^2 := mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hx.1)
  have hw : (1-x)*(B x*deriv h x^2) ≤ (B x*deriv h x)^2 :=
    (mul_le_mul_of_nonneg_right (B_lower hx) (mul_nonneg hb.le (sq_nonneg _))).trans_eq
      (by ring)
  rw [hs.regular.dual_square hx]
  have ha := (abs_sub (2*h x*dual h x-h x^2) (B x*deriv h x^2)).trans
    (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul (2*h x),abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sq_nonneg (h x)),abs_of_nonneg (mul_nonneg hb.le (sq_nonneg _))] at ha
  refine (mul_le_mul_of_nonneg_left ha hp.le).trans ?_
  linarith only [hu,hv,hw,hs.height_sq hx,hs.gradient_sq hx]

theorem square_domain : Domain (square h) := by
  refine from_bounds (C := 121*C^2) (D := 902*C^2) (M := 1043*C^2)
    hs.regular.square ?_ ?_ (fun _ hx => hs.flux_square_le hx)
    (fun _ hx => hs.dual_square_le hx)
  · have h₀ := hs.zero_flux
    rw [flux] at h₀
    rw [hs.regular.flux_square zero_level]
    simp only [mul_zero,zero_mul,zero_add] at h₀ ⊢
    rw [h₀,mul_zero]
  intro x hx
  rw [square,abs_of_nonneg (sq_nonneg _)]
  exact hs.height_sq hx

end Slice

end Green
end PeriodicFronts
