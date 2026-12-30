module
public import Solutions.PastCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact equations for the normalized cumulative and field differences
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Z : ℝ → X d}

structure Vector where
  e : ℝ → ℝ
  G : ST
  h : ST
  k : ST

def secant (a : ℝ) (Y Z : ℝ → X d) (n m : ST) : Vector where
  e t := (electric Y t - electric Z t)/a
  G t x := primitiveGap (Y t) (Z t) x / a
  h t x := 4*(n t x-m t x)/a
  k t x := 4*(deriv (n t) x-deriv (m t) x)/a

def cubicSlope (x y : ℝ) :=
  3-10*((x+3/50)^2+(x+3/50)*(y+3/50)+(y+3/50)^2)

theorem cubic_slope (x y : ℝ) :
    PeriodicFronts.R x - PeriodicFronts.R y = cubicSlope x y*(x-y) := by
  unfold PeriodicFronts.R cubicSlope
  ring

theorem cubic_diag (x : ℝ) : cubicSlope x x = deriv PeriodicFronts.R x := by
  rw [(R_deriv x).deriv,cubicSlope]
  ring

def Vector.rateE (V : Vector) (η : ℝ) (E A : ℝ → ℝ) (t : ℝ) :=
  beta/η * (cubicSlope (E t) (A t) * V.e t - V.G t 0)

def Vector.rateG (V : Vector) (ε : ℝ) (E : ℝ → ℝ) (n m : ST) (t x : ℝ) :=
  ε * V.k t x + F (E t) * (1-n t x-m t x)*V.h t x + 28*V.e t * (m t x*(1-m t x))

structure Vector.Law (V : Vector) (ε η : ℝ) (E A : ℝ → ℝ) (n m : ST) (t : ℝ) : Prop where
  electric : HasDerivAt V.e (V.rateE η E A t) t
  mass : ∀ x, HasDerivAt (fun s => V.G s x) (V.rateG ε E n m t x) t
  first : ∀ x, HasDerivAt (V.G t) (V.h t x) x
  second : ∀ x, HasDerivAt (V.h t) (V.k t x) x

theorem secant_law (hy : Slice ε η Y n t) (hz : Slice ε η Z m₀ t) (a : ℝ) :
    (secant a Y Z n m₀).Law ε η (electric Y) (electric Z) n m₀ t := by
  constructor
  · refine ((hy.field.sub hz.field).div_const a).congr_deriv ?_
    rw [Vector.rateE,secant]
    dsimp only
    rw [gap_zero,feedback,feedback,electric,electric]
    have hi := cubic_slope (field (base (Y t))) (field (base (Z t)))
    rw [eq_add_of_sub_eq hi]
    ring
  · intro x
    refine ((((hy.mass x).sub (hz.mass x)).const_mul 4).div_const a).congr_deriv ?_
    simp only [Vector.rateG,secant,F]
    ring
  · intro x
    exact (((hy.space x).sub (hz.space x)).const_mul 4).div_const a
  · intro x
    exact ((((hy.smooth.differentiable (by norm_num) x).hasDerivAt).sub
      ((hz.smooth.differentiable (by norm_num) x).hasDerivAt)).const_mul 4).div_const a

end PastFlow

end Attract

end PeriodicFronts
