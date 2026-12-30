module
public import Solutions.ModeTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial differentiation and superposition by a constant time shift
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


theorem second_combine (hf : Mix.Smooth f) (hg : Mix.Smooth g) (b : ℝ)
    (hy : y ∈ openLevels) :
    deriv (deriv (fun x => f x + b*g x)) y =
      deriv (deriv f) y + b*deriv (deriv g) y := by
  have hh : EqOn (deriv (fun x => f x+b*g x)) (fun x => deriv f x+b*deriv g x)
      openLevels := fun _ hx => ((Mix.diff hf hx).fun_add ((Mix.diff hg hx).const_mul b)).deriv
  exact (hh.deriv isOpen_Ioo hy).trans
    ((Mix.twice hf hy).fun_add ((Mix.twice hg hy).const_mul b)).deriv

namespace Mode

def change (P J : Mode) (f : ℝ → ℝ) : Mode where
  e t := P.e t + f t*J.e t
  G t x := P.G t x + f t*J.G t x

theorem Regular.space (h : P.Regular) (t : ℝ) : Mix.Smooth (P.G t) :=
  fun x hx => ((h.mass t hx).comp x (g := Function.uncurry P.G)
    (f := fun y => (t,y)) (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

theorem Regular.cont (h : P.Regular) (I : Set ℝ) :
    ContinuousOn (Function.uncurry P.G) (I ×ˢ openLevels) :=
  fun _ h₁ => (h.mass _ h₁.2).continuousAt.continuousWithinAt

theorem Regular.combine (hp : P.Regular) (hj : J.Regular) (b : ℝ) :
    (P.change J (fun _ => b)).Regular :=
  ⟨hp.field.add (contDiff_const.mul hj.field),fun t {x} hx =>
    (hp.mass t hx).add (contDiffAt_const.mul (hj.mass t hx))⟩

theorem Regular.second (hp : P.Regular) (hj : J.Regular) (f : ℝ → ℝ) (t : ℝ)
    (hx : x ∈ openLevels) :
    deriv (deriv ((P.change J f).G t)) x =
      deriv (deriv (P.G t)) x + f t * deriv (deriv (J.G t)) x :=
  second_combine (hp.space t) (hj.space t) _ hx

theorem Equation.combine (hp : P.Equation ε η s E Q Z) (hj : J.Equation ε η s E Q Z)
    (b : ℝ) : (P.change J (fun _ => b)).Equation ε η s E Q Z := by
  refine ⟨hp.toRegular.combine hj.toRegular b,?_,?_,?_⟩
  · intro t y hy
    refine ((hp.primitive t hy).fun_add ((hj.primitive t hy).const_mul b)).congr_deriv ?_
    rw [hp.second hj.toRegular _ t hy]
    simp only [change]
    ring
  · intro t ht
    refine ((hp.voltage ht).fun_add ((hj.voltage ht).const_mul b)).congr_deriv ?_
    simp only [change]
    ring
  · intro t ht y hy
    simp only [change,hp.even ht hy,hj.even ht hy]

end Mode


end PastFlow

end Attract

end PeriodicFronts
