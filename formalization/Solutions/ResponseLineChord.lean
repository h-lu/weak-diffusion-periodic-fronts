module
public import Solutions.ResponseLineBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-!
# Quadratic denominator products in the interpolation variable
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseLine
open Stationary TrialFlow RationalResponse MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {d₀ d₁ d₂ d₃ d₄ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}

def cross (s u : ℝ) := 2+11/40*(s+u+3/10*s*u)

def lead (s t : ℝ) := 1+3/20*(s+t)

def Fits (a b c s t u v : ℝ) : Prop :=
  Test a b (c*lead s t) (c*lead u v)
    (blend s*blend t) (blend s*cross t v + cross s u*blend t)
    (blend s*blend v + cross s u*cross t v + blend u*blend t)
    (cross s u*blend v + blend u*cross t v) (blend u*blend v)

theorem interpolation (he : l+r=1) (s u : ℝ) :
    blend (s*l+u*r) = quad (blend s) (cross s u) (blend u) l r := by
  unfold blend quad cross
  linear_combination -(1+l+r+11/40*(s*l+u*r))*he

theorem numerator (he : l+r=1) (c s t u v : ℝ) :
    c*lead (s*l+u*r) (t*l+v*r) = c*lead s t*l + c*lead u v*r := by
  unfold lead
  linear_combination -c*he

theorem Fits.bound (h : Fits a b c s t u v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (he : l+r=1) :
    c*factor (s*l+u*r) (t*l+v*r) ≤ a*l+b*r := by
  have hx : 0 ≤ s*l+u*r := by positivity
  have hy : 0 ≤ t*l+v*r := by positivity
  change c*(lead _ _ / _) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (blend_pos hx) (blend_pos hy)),
    numerator he,interpolation he,interpolation he,multiply]
  exact linear h hl hr he

end ResponseLine

end PeriodicFronts
