module
public import Solutions.TracePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The dual norm inequality and its two-test version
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

theorem completing (hx : 0 ≤ x) (h : ∀ l : ℝ, 2*l*y ≤ l^2*x+z) :
    y^2 ≤ x*z := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he,zero_mul]
    by_cases hy : y = 0
    · simp [hy]
    have hv := h ((z+2)/(2*y))
    have hh : 2*((z+2)/(2*y))*y = z+2 := by field_simp
    rw [← he,mul_zero,zero_add,hh] at hv
    linarith
  have hh := h (y/x)
  field_simp at hh
  linarith only [hh]

theorem read_linear (hu : Smooth U) (hz : z ∈ levels) (S : Test) (l : ℝ) :
    2*l*read z U S ≤ l^2 * cost U z + gram z S S := by
  have hi := ((density_cont hu).mono (shorter hz)).intervalIntegrable_of_Icc
    (μ := volume) hz.1
  rw [read,cost,gram,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.1,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (gram_int _ _ le_rfl hz hz.1)]
  refine intervalIntegral.integral_mono_on hz.1 ((read_int hu S le_rfl hz hz.1).const_mul _)
    ((hi.const_mul _).add (gram_int _ _ le_rfl hz hz.1)) ?_
  intro x hx
  have hc := Reset.Law.segment_square (D := S.slope x) (l := l) zero_le_one
    (B_pos (levels_open (shorter hz hx))) le_rfl (deriv U x)
  simp only [density,summand,readAt]
  linarith only [hc,sq_nonneg (l*U x - S.base)]

theorem read_square (hu : Smooth U) (hz : z ∈ levels) (S : Test) :
    (read z U S)^2 ≤ cost U z * gram z S S :=
  completing (cost_nonneg _ hz) (read_linear hu hz S)

theorem two_tests (hu : Smooth U) (hz : z ∈ levels) (a : ℝ) (S : Test) (b : ℝ) (T : Test) :
    (a * read z U S + b * read z U T)^2 ≤ cost U z *
      (a^2 * gram z S S + 2*a*b * gram z S T + b^2 * gram z T T) := by
  rw [← read_mix hu hz,← gram_square hz]
  exact read_square hu hz _

end TraceCost

end PeriodicFronts
