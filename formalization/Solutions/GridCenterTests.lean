module
public import Solutions.GridOuterMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous interior and exterior comparisons with the center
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

def Frame.centerLow (S : Frame) (P : Band) (s₀ j i : ℕ) :=
  decide (0 < i) && S.outsideLow P s₀ i && S.insideLow P s₀ j (base-i)

def Frame.centerHigh (S : Frame) (P : Band) (s₀ i : ℕ) :=
  decide (0 < i) && S.outsideHigh P s₀ i && S.insideHigh P s₀ (base-i)

theorem compl_val (hi : i ≤ base) : val (base-i) = 1-val i := by
  rw [sub hi,one]

variable (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include h hn hf hw

theorem Inside.center_low (hp : Hit P p) (ht : 0 < p) (hs : p*Sweep.reach f ≤ val s₀)
    (he : S.centerLow P s₀ j i = true) : p ≤ center d f w := by
  simp only [Frame.centerLow,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hi,ho⟩,hh⟩ := he
  obtain ⟨hu,h₀⟩ := h.outside_low hn hp ho
  obtain ⟨_,hj,hji,h₁⟩ := h.low_test hn hp hh
  rw [compl_val hu] at hji h₁
  exact MassDistance.certify_floor hf hw hn ht hs
    ⟨pos hi,(closed hu).2⟩ hj hji h₀ h₁.le

theorem Inside.center_high (hp : Hit P p) (ht : 0 < p) (hs : val s₀ ≤ p*Sweep.reach f)
    (he : S.centerHigh P s₀ i = true) : center d f w ≤ p := by
  simp only [Frame.centerHigh,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hi,ho⟩,hh⟩ := he
  obtain ⟨hu,hp',h₀⟩ := h.outside_high hn hp ho
  obtain ⟨_,_,h₁⟩ := h.high_test hn hp hh
  rw [compl_val hu] at h₁
  exact MassDistance.certify_ceiling hf hw hn ht hp' hs ⟨pos hi,(closed hu).2⟩ h₀ h₁.le

end Grid

end PeriodicFronts
