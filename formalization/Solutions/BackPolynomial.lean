module
public import Solutions.BackSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial certificates for three bounds on the negative charge
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open ShellBound

theorem constant_test (hu : 0 ≤ u) :
    ((105/1000)*(522/1000*(1+u)+4/25*(1+522/1000*u)))^2 ≤
      (629/1000*(4/25)*(1+522/1000*u))^2 * (1+4/125*u) := by
  linarith only [hu,sq_nonneg u,pow_nonneg hu 3,sq_nonneg (u-6),
    mul_nonneg hu (sq_nonneg (u-6))]

theorem quadratic_test (hx : 0 ≤ x) :
    (105/1000*(x^2+27/10))^2 ≤ (629/1000*(27/10))^2 * (1+4/125*(x*poly x^2)) := by
  have ha := sq_nonneg (x-13/2)
  unfold poly
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,
    pow_nonneg hx 6,pow_nonneg hx 7,ha,mul_nonneg hx ha,mul_nonneg (sq_nonneg x) ha,
    mul_nonneg (pow_nonneg hx 3) ha,mul_nonneg (pow_nonneg hx 4) ha,
    mul_nonneg (pow_nonneg hx 5) ha]

theorem cubic_test (hx : 0 ≤ x) :
    (105/1000*(x^3+27))^2 ≤ (629/1000*27)^2 * (1+4/125*(x*poly x^2)) := by
  have ha := sq_nonneg (x-69/4)
  unfold poly
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,
    pow_nonneg hx 6,pow_nonneg hx 7,mul_nonneg (pow_nonneg hx 3) ha,
    mul_nonneg (pow_nonneg hx 4) ha,mul_nonneg (pow_nonneg hx 5) ha]

end BackDecay

end PeriodicFronts
