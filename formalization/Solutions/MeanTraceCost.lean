module
public import Solutions.MeanTraceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The projected energy and two bounds on the common comparison test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

theorem nonneg (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (a b : ℝ) :
    0 ≤ variance z a b x := by
  rw [← test_norm hz hp hx]
  exact gram_nonneg hz _

theorem value_square (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z)
    (he : U z = 0) (hx : x ∈ Icc 0 z) (a b : ℝ) :
    value U z a b x ^ 2 ≤ cost U z * variance z a b x := by
  rw [← test_read hu hz he hx,← test_norm hz hp hx]
  exact read_square hu hz _

theorem value_abs (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z)
    (he : U z = 0) (hx : x ∈ Icc 0 z) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hs : cost U z ≤ T^2) (hv : variance z a b x ≤ C^2) :
    |value U z a b x| ≤ C*T := by
  apply le_of_sq_le_sq _ (mul_nonneg hC hT)
  rw [sq_abs,mul_comm C,mul_pow]
  exact (value_square hu hz hp he hx a b).trans
    (mul_le_mul hs hv (nonneg hz hp hx a b) (sq_nonneg _))

theorem centered (hz : z ∈ levels) (hp : 0 < z) (x a b : ℝ) :
    variance z a b x =
      a*(a-b)*z + b^2*(distance z/4+tailLog z x)
        - (a*z+b*(distance z/2-firstCol z x))^2/distance z := by
  have hi := dist_pos hz hp
  unfold variance firstCol
  field_simp
  ring

theorem cap (hz : z ∈ levels) (hp : 0 < z) (x a b : ℝ) :
    variance z a b x ≤ a*(a-b)*z + b^2*(distance z/4+tailLog z x) := by
  rw [centered hz hp]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (dist_pos hz hp).le)

theorem end_value (hz : z ∈ levels) (hp : 0 < z) (a b : ℝ) :
    variance z a b z = a^2*(z-z^2/distance z) := by
  have hi := dist_pos hz hp
  rw [variance,col_last,tailLog,sub_self]
  field_simp
  ring

end MeanTrace

end PeriodicFronts
