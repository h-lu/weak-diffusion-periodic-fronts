module
public import Solutions.ObservationBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A grid bound for the Gram diagonal with a fixed slope
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow ObservationRate
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {l₀ r₀ θ h₀ : ℕ}

def diagCheck (i j θ h₀ : ℕ) : Bool :=
  let K := atGrid θ
  let F := column i j
  (K*K*dist i + F + tail i j + frac 16 125).le
    (atGrid h₀*atGrid h₀ + 2*K*F)

def topCheck (i j h₀ : ℕ) : Bool :=
  ((dist i).scale 1 4 + tail i j).le (atGrid h₀*atGrid h₀)

theorem diag_checked (hi : i < base) (hj : j ≤ i)
    (h : diagCheck i j θ h₀ = true) :
    square (val i) (val θ) (val j) + 16/125 ≤ (val h₀)^2 := by
  have hf := column_hit hi hj
  have ha := (((((grid θ).sq.mul (dist_hit hi)).add hf).add
    (tail_hit hj)).add (fraction 16 125))
  have hb := (grid h₀).sq.add (((numeral 2).mul (grid θ)).mul hf)
  have he := ha.le hb h
  norm_num only [Nat.cast_ofNat] at he
  unfold square
  linarith only [he]

theorem top_checked (hi : i < base) (hj : j ≤ i)
    (h : topCheck i j h₀ = true) :
    distance (val i)/4 + TraceCost.tailLog (val i) (val j) ≤ (val h₀)^2 := by
  have he := (((dist_hit hi).quot 4).add (tail_hit hj)).le (grid h₀).sq h
  rwa [Nat.cast_ofNat] at he

def pairCheck (i l₀ r₀ θ h₀ : ℕ) :=
  decide (l₀ ≤ i ∧ r₀ ≤ i ∧ i < base) &&
    diagCheck i l₀ θ h₀ && diagCheck i r₀ θ h₀ && topCheck i r₀ h₀

theorem pair_checked (h : pairCheck i l₀ r₀ θ h₀ = true) :
    PairTest (val i) (val θ) (val l₀) (val r₀) (val h₀) := by
  simp only [pairCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hr,hi⟩,ha⟩,hb⟩,hc⟩ := h
  exact ⟨level hi,nn _,mono hr,diag_checked hi hl ha,diag_checked hi hr hb,top_checked hi hr hc⟩

end Grid

end PeriodicFronts
