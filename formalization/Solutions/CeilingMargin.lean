module
public import Solutions.CeilingContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform strict dissipation at a possible high contact
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def loss (R p M : ℝ) := 2*(3*p-4*R)/M^2

theorem loss_pos (hp : 4*R/3 < p) (hM : 0 < M) : 0 < loss R p M :=
  div_pos (mul_pos (by norm_num) (by linarith only [hp])) (sq_pos_of_pos hM)

theorem scalar_margin (hp : 4*R/3 < p) (hc : p ≤ C) (hr : 0 < r)
    (hb : 0 < b) (hm : b ≤ M) (he : C-R+r ≤ b) :
    2*C/b^2 ≤ 2/r - loss R p M := by
  have ha : 4*(C-R)*r ≤ b^2 := by
    rcases le_total 0 (C-R+r) with h|h
    · linarith only [sq_nonneg (C-R-r),pow_le_pow_left₀ h he 2]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hr.le,sq_nonneg b,sq_nonneg r]
  have h₁ : 2*C/b^2 ≤ 2/r - 2*(3*p-4*R)/b^2 := by
    field_simp
    linarith only [ha,mul_le_mul_of_nonneg_right hc hr.le]
  exact h₁.trans (sub_le_sub_left (div_le_div_of_nonneg_left (by linarith only [hp])
    (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hm 2)) _)

def jet (f : Shape) (x s : ℝ) :=
  deriv (deriv f.u) x * (1 / f.vel s x ^ 2) - (2*(deriv f.u x)^2) * (1 / f.vel s x ^ 3)

variable (h : Readout d k M f)
include h

theorem truncated (hl : l ∈ levels) (hx : x ∈ Icc (-l) l) (hs : s ∈ band) :
    parabola l x * f.vel s x ≤ M := by
  have hy : |x| ∈ levels := ⟨abs_nonneg _,(abs_le.mpr hx).trans_lt hl.2⟩
  have hb : parabola l x ≤ B |x| := by
    rw [parabola,B,sq_abs]
    exact sub_le_sub_right (by simpa only [one_pow] using pow_le_pow_left₀ hl.1 hl.2.le 2) _
  rw [Shape.vel,← slope_abs h.regular (abs_lt.mp hy.2)]
  exact (mul_le_mul_of_nonneg_right hb (h.valid.vel_pos hs hy).le).trans
    ((h.read s hs).slope _ hy).2

theorem margin (hl : l ∈ levels) (hx : x ∈ Icc (-l) l)
    (hh : 0 < parabola l x) (hp : 4*cap d/3 < p)
    (hc : p ≤ height l (cap d) f x) (hm : IsLocalMax (height l (cap d) f) x)
    (hs : s ∈ band) :
    jet f x s ≤ 2*f.P s 0 - loss (cap d) p M := by
  have hi : x ∈ openLevels := abs_lt.mp ((abs_le.mpr hx).trans_lt hl.2)
  obtain ⟨he,hd⟩ := spatial h.regular hi hm
  have hv := Moving.pos h.valid h.regular hs hi
  have hr := r_cap h.valid hs
  have hb : f.vel s x ≤ f.u x + cap d := add_le_add_right hr _
  have ha : height l (cap d) f x - cap d + f.r s ≤ parabola l x * f.vel s x := by
    unfold height Shape.vel
    linarith only [mul_nonneg (sub_nonneg.mpr (parabola_bounds hl hx).2)
      (sub_nonneg.mpr hr)]
  refine (jet_bound hh hv hb he hd).trans ((scalar_margin hp hc (r_pos h hs)
    (mul_pos hh hv) (truncated h hl hx hs) ha).trans ?_)
  rw [show 2/f.r s = 2*(1/f.r s) by ring]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (center_inverse h hs) (by norm_num)) _

end Ceiling

end PeriodicFronts
