module
public import Solutions.GridEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The strict scalar comparison ruling out a peak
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
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}

def Frame.budget (S : Frame) : Band := 1-frac 2 75*S.cap

theorem Inside.budget (h : Inside d f S) (hn : Near d) :
    Hit S.budget (EdgeGain.budget d) := by
  have he := (fraction 2 75).mul h.cap
  norm_num only [Nat.cast_ofNat] at he
  exact exact_one.sub he (by linarith only [(cap_spec hn).1.2])

def dissipates (S : Frame) (i rate n : ℕ) (A : Band) : Bool :=
  let C := 2*atGrid i
  let V := A+atGrid rate*atGrid n
  C.le 1 && (V*V).lt ((1-C)*S.budget)

theorem dissipation (h : Inside d f S) (hn : Near d)
    (ha : Hit P a) (he : dissipates S i rate n P = true) :
    (a+val rate*val n)^2 < (1-2*val i)*EdgeGain.budget d := by
  simp only [dissipates,Bool.and_eq_true] at he
  have ht := (numeral 2).mul (grid i)
  exact (ha.add ((grid rate).mul (grid n))).sq.lt
    ((exact_one.sub ht (ht.le exact_one he.1)).mul (h.budget hn)) he.2

structure LocalTest where
  inner : Inner
  edge : EdgeTest

def LocalTest.ok (B : LocalTest) (S : Frame) (n : ℕ) (A : Band) : Bool :=
  B.inner.ok S.crossing.lo S.crossing.hi S.mass.lo S.reach.hi &&
  B.edge.ok S B.inner.observation.rate B.inner.interior.weight.edge &&
  dissipates S B.inner.interior.bound B.inner.observation.rate n A

end Grid

end PeriodicFronts
