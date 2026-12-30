module
public import Solutions.GridShellMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing the exponential lower bound by one logarithm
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

def logOK (m : ℕ) (P : Band) :=
  decide (0 < m ∧ 548*m ≤ 525*base) && P.le (logRatio (525*base) (548*m))

theorem log_exp_ok (hp : Hit P x) (h : logOK m₀ P = true) :
    0 < val m₀ ∧ ShellBound.factor*val m₀*exp x ≤ 1 := by
  simp only [logOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,he⟩,hc⟩ := h
  have ht := hp.le (ratio_log (Nat.mul_pos (by decide : 0 < 548) hm) he) hc
  rw [factor,factor,one,mul_one,Nat.cast_ofNat,Nat.cast_ofNat] at ht
  exact ⟨pos hm,ScaledTail.exp_check (pos hm) ht⟩

def decayBand (L P : Band) : Band := L*(frac 1 2+(L*(2-P)).scale 1 24)

theorem Hit.decay (hl : Hit Q l) (hp : Hit P ρ) (hi : P.hi ≤ base) :
    Hit (decayBand Q P) (ShellBound.decay l ρ) := by
  have ht := hl.mul ((fraction 1 2).add ((hl.mul (hp.twice_sub hi)).quot 24))
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at ht
  exact ht

end Grid

end PeriodicFronts
