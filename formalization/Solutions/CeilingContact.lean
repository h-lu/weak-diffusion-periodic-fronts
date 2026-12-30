module
public import Solutions.CeilingBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The truncated parabola and signed second derivative at contact
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def parabola (l x : ℝ) := l^2 - x^2

def height (l R : ℝ) (f : Shape) (x : ℝ) := parabola l x * (f.u x + R)

theorem parabola_deriv (l x : ℝ) : HasDerivAt (parabola l) (-2*x) x :=
  (((hasDerivAt_id' x).fun_pow 2).const_sub (l^2)).congr_deriv (by ring)

theorem parabola_bounds (hl : l ∈ levels) (hx : x ∈ Icc (-l) l) :
    parabola l x ∈ Icc 0 1 := by
  unfold parabola
  have h₀ : x^2 ≤ l^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
  exact ⟨sub_nonneg.mpr h₀,(sub_le_self _ (sq_nonneg _)).trans
    (by simpa using pow_le_pow_left₀ hl.1 hl.2.le 2)⟩

theorem spatial (hr : RegularSlope f.u) (hx : x ∈ openLevels)
    (hm : IsLocalMax (height l R f) x) :
    parabola l x * deriv f.u x = 2*x*(f.u x+R) ∧
    parabola l x * deriv (deriv f.u) x ≤ 4*x*deriv f.u x + 2*(f.u x+R) := by
  let D := fun y => -2*y*(f.u y+R) + parabola l y * deriv f.u y
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt (height l R f) (D y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (parabola_deriv l y).fun_mul ((slope_diff hr hy).add_const R)
  have he := ((((hasDerivAt_id' x).const_mul (-2)).fun_mul
    ((slope_diff hr hx).add_const R)).fun_add
      ((parabola_deriv l x).fun_mul (slope_twice hr hx)))
  obtain ⟨ha,hb⟩ := spatial_max_sign hm hd he
  unfold D at ha
  constructor
  · linarith only [ha]
  linarith only [hb]

theorem jet_bound (hh : 0 < H) (hv : 0 < V) (hle : V ≤ X)
    (he : H*u = 2*x*X) (hd : H*v ≤ 4*x*u + 2*X) :
    v*(1/V^2) - (2*u^2)*(1/V^3) ≤ 2*(H*X)/(H*V)^2 := by
  have h₁ : 0 ≤ 2*x*u := by
    apply nonneg_of_mul_nonneg_right _ (hv.trans_le hle)
    linarith only [mul_nonneg hh.le (sq_nonneg u),congrArg (· * u) he]
  have h₂ : H*v*V - 2*H*u^2 ≤ 2*X*V := by
    linarith only [mul_le_mul_of_nonneg_right hd hv.le,
      mul_le_mul_of_nonneg_left hle h₁,congrArg (· * u) he]
  field_simp
  linarith only [h₂]

end Ceiling

end PeriodicFronts
