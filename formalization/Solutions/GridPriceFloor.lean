module
public import Solutions.GridPrimitiveSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pair of lower bounds for pressure and scaled pressure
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

structure Price where
  plain : ℕ
  scaled : ℕ

def Price.Bounds (A : Price) (f : Shape) (p : ℝ) :=
  val A.plain ≤ p ∧ val A.scaled ≤ p*Sweep.reach f

def Price.ok (A : Price) : Bool := decide (0 < A.plain ∧ 0 < A.scaled)

def Price.widthOK (A : Price) (S : Frame) (n : ℕ) :=
  A.ok && decide (n ≤ S.cap.lo) && S.outsideHigh (atGrid A.plain) A.scaled n

variable {L : Price}

theorem Price.Bounds.mono (h : L.Bounds f p) (hf : f.Valid d) (he : p ≤ q) :
    L.Bounds f q :=
  ⟨h.1.trans he,h.2.trans (mul_le_mul_of_nonneg_right he (Sweep.reach_pos hf).le)⟩

theorem Price.pos (h : L.ok = true) : 0 < val L.plain ∧ 0 < val L.scaled := by
  simp only [ok,decide_eq_true_eq] at h
  exact ⟨Grid.pos h.1,Grid.pos h.2⟩

theorem price_width (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hl : L.Bounds f p) (he : L.widthOK S n = true) :
    val n ≤ CutCost.widthEnd d f w p := by
  simp only [Price.widthOK,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he
  have ht := (Price.pos h₁).1.trans_le hl.1
  obtain ⟨_,hs,hc⟩ := h.outside_high hn (grid L.plain) h₃
  exact ObservedCut.width_test hn hf hw ht ⟨nn _,h.cap.lower h₂⟩ hs hl.2
    (hc.trans (mul_le_mul_of_nonneg_right hl.1 hn.1.le))

theorem width_between (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hl : L.Bounds f p) (hr : L.Bounds f q) (he : L.widthOK S n = true) :
    ∀ t ∈ uIcc p q, val n ≤ CutCost.widthEnd d f w t := by
  intro t ht
  apply price_width h hn hf hw _ he
  rcases le_total p q with h₀|h₀
  · exact hl.mono hf ((min_eq_left h₀).ge.trans ht.1)
  exact hr.mono hf ((min_eq_right h₀).ge.trans ht.1)

end Grid

end PeriodicFronts
