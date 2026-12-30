module
public import Solutions.GridOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Outward rounding of the strict obstruction tests
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

def Slab.lateral (S : Slab) (k : ℕ) :=
  upRate S.bill k 100 + upMul S.cap S.tail

def Slab.edge (S : Slab) :=
  upRate (upMul S.diagonal S.radius) 798 1000

def Slab.clearOK (S : Slab) (i k : ℕ) : Bool := decide (
  9997*(2*i+S.edge)+10000*upMul (S.lateral k) (S.lateral k) < 9997*base)

theorem lateral (S : Slab) (n : ℕ) :
    (val S.bill*((n:ℝ)/100)+val S.cap*val S.tail)^2 ≤
      val (upMul (S.lateral n) (S.lateral n)) := by
  have hh := add_le_add (high_rate S.bill n 100) (hi_mul S.cap S.tail)
  rw [Nat.cast_ofNat,← add] at hh
  have hb := nn S.bill
  have hc := nn S.cap
  have ht := nn S.tail
  have hn := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq (val _)] at hn
  exact hn.trans (hi_mul _ _)

theorem edge (S : Slab) :
    798/1000*val S.diagonal*val S.radius ≤ val S.edge := by
  have he := high_rate (upMul S.diagonal S.radius) 798 1000
  simp only [Nat.cast_ofNat] at he
  rw [Slab.edge]
  linarith only [he,hi_mul S.diagonal S.radius]

theorem clear_ok (hc : S.clearOK i n = true) (ha : a ≤ val i) :
    Clear (val S.cap) (val S.diagonal) (val S.radius) (val S.tail) a (val S.bill) ((n:ℝ)/100) := by
  unfold Slab.clearOK at hc
  have he := strict (of_decide_eq_true hc)
  simp only [add,factor,Nat.cast_ofNat,one] at he
  rw [Clear]
  linarith only [he,lateral S n,edge S,ha]

end Grid

end PeriodicFronts
