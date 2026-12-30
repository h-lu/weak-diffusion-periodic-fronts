module
public import Solutions.TraceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bilinear identities for bounded tests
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

theorem gram_comm (z : ℝ) (S T : Test) : gram z S T = gram z T S := by
  apply intervalIntegral.integral_congr
  intro x _
  unfold summand
  ring

theorem read_mix (hu : Smooth U) (hz : z ∈ levels) (a : ℝ) (S : Test) (b : ℝ) (T : Test) :
    read z U (mix a S b T) = a * read z U S + b * read z U T := by
  unfold read
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((read_int hu S le_rfl hz hz.1).const_mul _)
      ((read_int hu T le_rfl hz hz.1).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [readAt,mix]
  ring

theorem gram_mix (hz : z ∈ levels) (a : ℝ) (S : Test) (b : ℝ) (T L : Test) :
    gram z (mix a S b T) L = a * gram z S L + b * gram z T L := by
  unfold gram
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((gram_int S L le_rfl hz hz.1).const_mul _)
      ((gram_int T L le_rfl hz hz.1).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [summand,mix]
  ring

theorem gram_mix_right (hz : z ∈ levels) (a : ℝ) (S : Test) (b : ℝ) (T L : Test) :
    gram z L (mix a S b T) = a * gram z L S + b * gram z L T := by
  rw [gram_comm,gram_mix hz,gram_comm z S,gram_comm z T]

theorem gram_square (hz : z ∈ levels) (a : ℝ) (S : Test) (b : ℝ) (T : Test) :
    gram z (mix a S b T) (mix a S b T) =
    a^2 * gram z S S + 2*a*b * gram z S T + b^2 * gram z T T := by
  rw [gram_mix hz,gram_mix_right hz,gram_mix_right hz,gram_comm z T S]
  ring

theorem gram_nonneg (hz : z ∈ levels) (S : Test) : 0 ≤ gram z S S := by
  refine intervalIntegral.integral_nonneg hz.1 fun x hx => ?_
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _)
    (one_div_pos.mpr (B_pos (levels_open (shorter hz hx)))).le)

end TraceCost

end PeriodicFronts
