module
public import Solutions.GridLocalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of simultaneous price bounds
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

def Price.le (A B : Price) := decide (A.plain ≤ B.plain ∧ A.scaled ≤ B.scaled)

def Price.both (A B : Price) : Price := ⟨max A.plain B.plain,max A.scaled B.scaled⟩

def Price.common (A B : Price) : Price :=
  ⟨min A.plain B.plain,min A.scaled B.scaled⟩

theorem Price.Bounds.weaken (h : U.Bounds f p) (hl : L.le U = true) : L.Bounds f p := by
  obtain ⟨hi,hj⟩ := of_decide_eq_true hl
  exact ⟨(Grid.mono hi).trans h.1,(Grid.mono hj).trans h.2⟩

theorem Price.Bounds.both (hl : L.Bounds f p) (hu : U.Bounds f p) :
    (L.both U).Bounds f p := by
  refine ⟨?_,?_⟩
  · change val (max L.plain U.plain) ≤ _
    rcases le_total L.plain U.plain with he|he
    · rw [max_eq_right he]; exact hu.1
    · rw [max_eq_left he]; exact hl.1
  · change val (max L.scaled U.scaled) ≤ _
    rcases le_total L.scaled U.scaled with he|he
    · rw [max_eq_right he]; exact hu.2
    · rw [max_eq_left he]; exact hl.2

theorem Price.Bounds.left (hl : L.Bounds f p) (U : Price) :
    (L.common U).Bounds f p :=
  ⟨(Grid.mono (min_le_left _ _)).trans hl.1,(Grid.mono (min_le_left _ _)).trans hl.2⟩

theorem Price.Bounds.right (hu : U.Bounds f p) (L : Price) :
    (L.common U).Bounds f p :=
  ⟨(Grid.mono (min_le_right _ _)).trans hu.1,(Grid.mono (min_le_right _ _)).trans hu.2⟩

def Frame.price (S : Frame) (i : ℕ) : Price := ⟨i,downMul i S.reach.lo⟩

theorem Inside.price (h : Inside d f S) (hp : val i ≤ p) :
    (S.price i).Bounds f p := ⟨hp,mul_low hp h.reach.1⟩

end Grid

end PeriodicFronts
