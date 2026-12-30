module
public import Solutions.GridUpperTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Covering the upper pressures by adjoining intervals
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
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}
variable {D : LineTest} {width₀ : ℕ}

inductive UpperParts where
  | last (test : UpperTest)
  | step (endPoint : ℕ) (test : UpperTest) (rest : UpperParts)

def UpperParts.ok (S : Frame) (n : ℕ) (L : Price) (j : ℕ) : UpperParts → ℕ → Bool
  | .last test, i => test.ok S n L i j
  | .step o test rest, i => test.ok S n L i o && ok S n L j rest o

theorem UpperParts.exclude (D : UpperParts) (hn : Grid.Norm S (val n))
    (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w))
    (hi : val i ≤ TrialFlow.project d (G 0) w)
    (hj : TrialFlow.project d (G 0) w ≤ val j)
    (he : D.ok S n L j i = true) : False := by
  induction D generalizing i with
  | last test => exact test.exclude hn hp h ho hl hi hj he
  | step o test rest ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
    rcases le_total (TrialFlow.project d (G 0) w) (val o) with ht|ht
    · exact test.exclude hn hp h ho hl hi ht ha
    exact ih ht hb

inductive Upper where
  | skip (high : ℕ)
  | check (low high : ℕ) (parts : UpperParts)

def Upper.ok (A : Upper) (S : Frame) (n : ℕ) (L : Price) :=
  match A with
  | .skip j => S.highOK j && S.startOK L j
  | .check i j parts => S.highOK j && S.startOK L i && parts.ok S n L j i

theorem Upper.noUpper {A : Upper} (hn : Grid.Norm S (val n))
    (ha : F.ok S = true) (he : A.ok S n F.price = true) : NoUpper S := by
  cases A with
  | skip j =>
    obtain ⟨hh,hs⟩ := Bool.and_eq_true_iff.mp he
    exact upper_skip ha hh hs
  | check i j parts =>
    intro d w G hp h ho
    simp only [Upper.ok,Bool.and_eq_true] at he
    obtain ⟨⟨hh,hs⟩,ht⟩ := he
    have hl := F.bound hp h ha
    exact parts.exclude hn hp h ho hl (h.start hp ho hl hs).le (h.high hp ho hh) ht

end Grid

end PeriodicFronts
