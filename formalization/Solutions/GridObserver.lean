module
public import Solutions.GridDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite high-crossing and response tests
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

structure Observer where
  left : ℕ
  right : ℕ
  slope : ℕ
  height : ℕ

def Observer.rate (O : Observer) := upRate O.height 14 25

def Observer.position (O : Observer) (j i a b : ℕ) :=
  decide (0 < j ∧ O.left ≤ j ∧ (i ≤ O.right ∨ point 45000 ≤ O.right)) &&
  (atGrid O.left * (atGrid a + atGrid j * atGrid b)).le (atGrid a * atGrid j)

def Observer.ok (O : Observer) (j i a b : ℕ) :=
  O.position j i a b && decide (0 < O.height) && pairCheck i O.left O.right O.slope O.height

variable {O : Observer} {m₀ d₀ : ℕ}

theorem Observer.bracket (hn : Near d) (hf : f.Valid d)
    (hz : f.z sLow ∈ Icc (val j) (val i)) (hm : val m₀ ≤ scaledMass d)
    (hd : Sweep.reach f ≤ val d₀)
    (h : O.position j i m₀ d₀ = true) :
    f.z sHigh ∈ Icc (val O.left) (val O.right) := by
  simp only [position,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hj,hl,hr⟩,he⟩ := h
  constructor
  · exact high_floor hn hf (pos hj) hz.1 (nn m₀) hm hd (nn O.left) (mono hl)
      (((grid O.left).mul ((grid m₀).add ((grid j).mul (grid d₀)))).le
        ((grid m₀).mul (grid j)) he)
  apply high_upper hn hf hz.2
  rcases hr with hr|hr
  · exact Or.inl (mono hr)
  have hp := mono hr
  rw [single] at hp
  exact Or.inr (by norm_num at hp; linarith only [hp])

theorem Observer.response (hp : Recur.Peak d w G)
    (hz : (G 0).z sLow ∈ Icc (val j) (val i)) (hm : val m₀ ≤ scaledMass d)
    (hd : Sweep.reach (G 0) ≤ val d₀)
    (h : O.ok j i m₀ d₀ = true) :
    ObservedCut.Global d (G 0) w (val O.rate) ∧
      RationalResponse.Caps d (G 0) w (val O.rate) (val O.rate) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hh⟩,hc⟩ := h
  have hf := hp.occurs.1 0
  refine (pair_checked hc).response hp.near hf hp.speed
    (occurs_regular hp.occurs hp.near.low hp.speed 0) hz.2
    (bracket hp.near hf hz hm hd he) (pos hh) ?_ (min_le_right _ _)
  rw [mul_comm]
  have hh' := high_rate O.height 14 25
  norm_num only [Nat.cast_ofNat] at hh'
  exact hh'

end Grid

end PeriodicFronts
