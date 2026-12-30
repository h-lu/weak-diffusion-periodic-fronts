module
public import Solutions.GridShellLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Directed bounds for the two coefficients of the shell exponent
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}

structure ShellTest where
  price : ℕ
  density : ℕ
  rate : ℕ
  tangent : ℕ

def ShellTest.argument (K : ShellTest) (S : Frame) :=
  (factorBand*(atGrid K.price*S.reach)).hi

def ShellTest.decay (K : ShellTest) (S : Frame) :=
  decayBand (atGrid (K.argument S)) S.cap

def ShellTest.quad (K : ShellTest) (S : Frame) :=
  (K.decay S*S.cap + (S.cap*S.cap).scale 1 8).lo

def ShellTest.rateOK (K : ShellTest) (S : Frame) : Bool :=
  (2*K.decay S).le (atGrid K.rate + 2*atGrid (K.quad S)*atGrid K.tangent +
    S.cap.scale 1 2)

def ShellTest.expOK (K : ShellTest) (S : Frame) :=
  logOK K.density (atGrid (K.quad S)*(atGrid K.tangent*atGrid K.tangent)+atGrid K.rate)

variable (K : ShellTest) (h : Inside d f S)

include h

theorem ShellTest.upper :
    ShellBound.factor*(val K.price*Sweep.reach f) ≤ val (K.argument S) :=
  (factor_hit.mul ((grid K.price).mul h.reach)).2

theorem ShellTest.decay_hit :
    Hit (K.decay S) (ShellBound.decay (val (K.argument S)) (capLength d)) :=
  (grid _).decay h.cap h.cap_le

theorem ShellTest.quad_le :
    val (K.quad S) ≤ ShellBound.decay (val (K.argument S)) (capLength d) *
      capLength d + capLength d^2/8 := by
  have hi := ((K.decay_hit h).mul h.cap).add (h.cap.sq.quot 8)
  norm_num only [Nat.cast_ofNat] at hi
  exact hi.1

theorem ShellTest.rate_le (hc : K.rateOK S = true) :
    2*ShellBound.decay (val (K.argument S)) (capLength d) - capLength d/2 ≤
      val K.rate + 2*val (K.quad S)*val K.tangent := by
  have hi := ((numeral 2).mul (K.decay_hit h)).le (((grid K.rate).add
    (((numeral 2).mul (grid (K.quad S))).mul (grid K.tangent))).add (h.cap.quot 2)) hc
  norm_num only [Nat.cast_ofNat] at hi
  exact sub_le_iff_le_add.mpr hi

end Grid

end PeriodicFronts
