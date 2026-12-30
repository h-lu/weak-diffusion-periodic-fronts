module
public import Solutions.GridBandOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact integers and directed rational coefficients
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def literal (n : ℕ) : Band := atGrid (n*base)
instance (n : ℕ) : OfNat Band n := ⟨literal n⟩

def Band.scale (P : Band) (n o : ℕ) : Band :=
  ⟨downRate P.lo n o,upRate P.hi n o⟩

def frac (n o : ℕ) : Band := (atGrid base).scale n o

theorem exact_zero : Hit (0:Band) 0 := by
  change Hit (atGrid (0*base)) 0
  rw [zero_mul]
  simpa only [zero] using grid 0

theorem exact_one : Hit (1:Band) 1 := by
  change Hit (atGrid (1*base)) 1
  rw [one_mul]
  simpa only [one] using grid base

theorem number (n : ℕ) : Hit (literal n) (n:ℝ) := by
  simpa only [literal,factor,one,mul_one] using grid (n*base)

theorem numeral (n : ℕ) [n.AtLeastTwo] :
    Hit (OfNat.ofNat n) (OfNat.ofNat n) := by
  have h := number (OfNat.ofNat n)
  rw [Nat.cast_ofNat] at h
  exact h

theorem Hit.scale (hp : Hit P x) (n o : ℕ) :
    Hit (P.scale n o) (x*((n:ℝ)/o)) := by
  have ht : 0 ≤ (n:ℝ)/o := by positivity
  exact ⟨(low_rate _ _ _).trans (mul_le_mul_of_nonneg_right hp.1 ht),
    (mul_le_mul_of_nonneg_right hp.2 ht).trans (high_rate _ _ _)⟩

theorem fraction (n o : ℕ) : Hit (frac n o) ((n:ℝ)/o) := by
  simpa only [frac,one,one_mul] using (grid base).scale n o

theorem Hit.sq (hp : Hit P x) : Hit (P*P) (x^2) := by rw [_root_.sq]; exact hp.mul hp

theorem Hit.cube (hp : Hit P x) : Hit (P*P*P) (x^3) := by rw [pow_succ]; exact hp.sq.mul hp

end Grid

end PeriodicFronts
