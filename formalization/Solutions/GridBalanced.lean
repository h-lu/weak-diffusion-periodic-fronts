module
public import Solutions.GridBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Excluding balanced pressure throughout a frame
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

def NoBalance (S : Frame) := ∀ ⦃d w G⦄, Recur.Peak d w G → Inside d (G 0) S →
  TrialFlow.project d (G 0) w = center d (G 0) w → False

def NoLower (S : Frame) := ∀ ⦃d w G⦄, Recur.Peak d w G → Inside d (G 0) S →
  TrialFlow.project d (G 0) w < center d (G 0) w → False

def NoUpper (S : Frame) := ∀ ⦃d w G⦄, Recur.Peak d w G → Inside d (G 0) S →
  center d (G 0) w < TrialFlow.project d (G 0) w → False

theorem branches (h₀ : NoBalance S) (h₁ : NoLower S) (h₂ : NoUpper S) : Excluded S := by
  intro d w G hp h
  rcases lt_trichotomy (TrialFlow.project d (G 0) w) (center d (G 0) w) with he|he|he
  · exact h₁ hp h he
  · exact h₀ hp h he
  · exact h₂ hp h he

def LocalTest.balanceOK (B : LocalTest) (S : Frame) (n : ℕ) (L : Price) :=
  B.commonOK S L && B.ok S n 0

theorem LocalTest.noBalance {A : CenterFloor} (hn : Grid.Norm S (val n))
    (ha : A.ok S = true) (he : B.balanceOK S n A.price = true) : NoBalance S := by
  intro d w G hp h hj
  obtain ⟨ho,hb⟩ := Bool.and_eq_true_iff.mp he
  have hl := A.bound hp h ha
  rw [← hj] at hl
  exact B.balanced hp h (B.common hp h hl ho) hn hb hj

end Grid

end PeriodicFronts
