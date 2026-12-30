module
public import Solutions.GridQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A cubic positivity criterion for a scaled Hardy potential
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}

def CubicFit (l τ m a k : ℝ) :=
  let u := 2*m*(1-a)
  let v := τ*m^2
  let s := a-a^2
  let t := 2*m*a*τ
  let w := τ*a^2
  k ≤ l*u ∧
  Dominates ((1+2*l)*v) ((1+2*l)*u+l*t) (l*s) (3*k) ∧
  Dominates ((2+l)*v) ((2+l)*u+(1+l)*t) ((1+l)*s+l*w) (3*k) ∧
  Dominates v (u+t) (s+w) k

theorem cubic_positive (hx : x ∈ Icc (0:ℝ) 1)
    (ha : k ≤ l*a) (hb : 3*k ≤ a+l*(2*a+b))
    (hc : 3*k ≤ 2*a+b+l*(a+b+c)) (hd : k ≤ a+b+c) :
    k ≤ (l-(l-1)*x)*(a+b*x+c*x^2) := by
  have h₁ := hx.1
  have h₂ := sub_nonneg.mpr hx.2
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ (1-x)^3 by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ x*(1-x)^2 by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ x^2*(1-x) by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ x^3 by positivity)]

theorem cubic_scaled (hl : 0 ≤ l) (hv : 0 ≤ v) (hθ : θ ∈ Icc (0:ℝ) 1)
    (ha : k ≤ l*u)
    (hb : Dominates ((1+2*l)*v) ((1+2*l)*u+l*t) (l*s) (3*k))
    (hc : Dominates ((2+l)*v) ((2+l)*u+(1+l)*t) ((1+l)*s+l*y) (3*k))
    (hd : Dominates v (u+t) (s+y) k)
    (hx : x ∈ Icc (0:ℝ) 1) :
    k*θ ≤ (l-(l-1)*x)*(u*θ+v*θ^2+(s+t*θ)*x+y*x^2) := by
  refine cubic_positive hx ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right ha hθ.1,
      mul_nonneg hl (mul_nonneg hv (sq_nonneg θ))]
  · linarith only [hb _ hθ]
  · linarith only [hc _ hθ]
  · linarith only [hd _ hθ]

end Grid

end PeriodicFronts
