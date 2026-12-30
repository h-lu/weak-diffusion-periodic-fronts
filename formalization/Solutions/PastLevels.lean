module
public import Solutions.PastPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# First and second derivatives of a variation at physical levels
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

structure Mode where
  e : ℝ → ℝ
  G : ST

def pointAt (d : ℝ) (n : ST) (t y : ℝ) := d + quantile d n t y

def onLevels (d s : ℝ) (n : ST) (A : Vector) : Mode where
  e t := A.e (t-s)
  G t y := A.G (t-s) (pointAt d n t y)

def pressure (d : ℝ) (n : ST) := inverseSlope (quantile d n)

variable {A : Vector}

theorem pressure_pos (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    0 < pressure d n t y :=
  div_pos one_pos (hn.slope_pos t hy)

theorem point_deriv (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (pointAt d n t) (1 / pressure d n t y) y := by
  rw [pressure,inverseSlope,one_div,one_div,inv_inv]
  exact ((hn.quantile_space t hy).differentiableAt (by simp)).hasDerivAt.const_add _

theorem History.first (h : History ε η ν T s Φ n A) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt ((onLevels d s n A).G t)
      (A.h (t-s) (pointAt d n t y) / pressure d n t y) y := by
  refine ((((h.linear.law (t-s)).first _).comp y (point_deriv h.profile t hy))).congr_deriv ?_
  rw [mul_one_div]

theorem History.second (h : History ε η ν T s Φ n A) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (deriv ((onLevels d s n A).G t))
      ((A.k (t-s) (pointAt d n t y) - A.h (t-s) (pointAt d n t y)*deriv (pressure d n t) y) /
        (pressure d n t y)^2) y := by
  have hp := pressure_pos h.profile t hy
  have hd : HasDerivAt (pressure d n t) (deriv (pressure d n t) y) y :=
    ((h.profile.pressure_smooth t hy).differentiableAt (by simp)).hasDerivAt
  have hh := ((h.linear.law (t-s)).second _).comp y (point_deriv h.profile t hy)
  refine ((hh.div hd hp.ne').congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply,mul_one_div,div_mul_cancel₀ _ hp.ne']
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact (h.first t hz).deriv

end PastFlow

end Attract

end PeriodicFronts
