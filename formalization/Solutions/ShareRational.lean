module
public import Solutions.WidthPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational envelope with explicit primitive for the mean observation share
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def denom (x : ℝ) := 1 + 33/100*x*(1+7/40*x)

def average (x y : ℝ) := (21/40) * (1+7/40*(x+y)) / (denom x * denom y)

def primitive (x : ℝ) := 21/40*x*(1+7/40*x)/denom x

theorem denom_pos (hx : 0 ≤ x) : 0 < denom x := by
  unfold denom
  positivity

theorem average_pos (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < average x y :=
  div_pos (by positivity) (mul_pos (denom_pos hx) (denom_pos hy))

theorem average_comm (x y : ℝ) : average x y = average y x := by
  rw [average,average,add_comm x,mul_comm (denom x)]

theorem primitive_sub (hx : 0 ≤ x) (hy : 0 ≤ y) :
    primitive y - primitive x = (y-x) * average x y := by
  have h := denom_pos hx
  have k := denom_pos hy
  unfold primitive average
  field_simp
  unfold denom
  ring

theorem algebra (hx : 0 ≤ x) :
    ((x-1) * poly x ^ 2 + 1) * (denom x)^2 ≤
      (21/40) * (1 + 7/40*(x+x)) * x * poly x ^ 4 := by
  unfold poly denom
  linarith only [sq_nonneg (x*(72/100-x)),mul_nonneg hx (sq_nonneg (x*(1/2-x))),
    pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,
    pow_nonneg hx 7,pow_nonneg hx 8,pow_nonneg hx 9,pow_nonneg hx 10,pow_nonneg hx 11,
    pow_nonneg hx 12,pow_nonneg hx 13,pow_nonneg hx 14]

end ShareBound

end PeriodicFronts
