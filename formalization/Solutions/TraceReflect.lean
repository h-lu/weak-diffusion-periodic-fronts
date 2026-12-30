module
public import Solutions.TraceGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic products by reflecting the trace against a test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U : ℝ → ℝ}

def reflect (z : ℝ) (U : ℝ → ℝ) (S T : Test) :=
  2*read z U S*read z U T - cost U z * gram z S T

theorem reflect_linear (hu : Smooth U) (hz : z ∈ levels) (S T : Test) (l : ℝ) :
    2*l*reflect z U S T ≤ l^2 * (cost U z * gram z S S) + cost U z * gram z T T := by
  unfold reflect
  linarith only [two_tests hu hz l S 1 T,sq_nonneg (l*read z U S-read z U T)]

theorem reflect_square (hu : Smooth U) (hz : z ∈ levels) (S T : Test) :
    (reflect z U S T)^2 ≤ (cost U z * √(gram z S S))^2 * gram z T T := by
  rw [mul_pow,sq_sqrt (gram_nonneg hz S)]
  exact (completing (mul_nonneg (cost_nonneg U hz) (gram_nonneg hz S))
    (reflect_linear hu hz S T)).trans_eq (by ring)

theorem reflect_mix (hu : Smooth U) (hz : z ∈ levels) (S : Test)
    (a : ℝ) (T : Test) (b : ℝ) (L : Test) :
    reflect z U S (mix a T b L) = a * reflect z U S T + b * reflect z U S L := by
  rw [reflect,read_mix hu hz,gram_mix_right hz]
  unfold reflect
  ring

def reflected (z : ℝ) (U : ℝ → ℝ) (S : Test) (x : ℝ) :=
  reflect z U S (probe z x)

theorem reflect_eq (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0) (S : Test)
    (hx : x ∈ Icc 0 z) :
    reflected z U S x = 2*read z U S*U x - cost U z * gram z S (probe z x) := by
  rw [reflected,reflect,read_probe hu hz he hx]

theorem reflect_end (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z) (he : U z = 0)
    (S : Test) : reflected z U S z = 0 := by
  rw [reflect_eq hu hz he _ (right_mem_Icc.mpr hz.1),he,probe,gram_mix_right hz,
    col_last,div_self (dist_pos hz hp).ne']
  ring

end TraceCost

end PeriodicFronts
