module
public import Solutions.GridInnerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Upper and lower tests on exterior mass at a grid radius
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

def Frame.outsideLow (S : Frame) (P : Band) (s₀ i : ℕ) :=
  decide (i ≤ base) && (P*S.gap).signed.le ((atGrid s₀).outerLo i)

def Frame.outsideHigh (S : Frame) (P : Band) (s₀ i : ℕ) :=
  decide (i ≤ base ∧ 0 < s₀) && ((atGrid s₀).outerHi i).le (P*S.gap).signed

variable (h : Inside d f S) (hn : Near d)
include h hn

theorem Inside.outside_low (hp : Hit P p) (he : S.outsideLow P s₀ i = true) :
    i ≤ base ∧ p*Plan.gap d ≤ MassDistance.outerLo (val s₀) (val i) := by
  simp only [Frame.outsideLow,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1,(hp.mul (h.gap hn)).signed.le ((grid s₀).outerLo he.1) he.2⟩

theorem Inside.outside_high (hp : Hit P p) (he : S.outsideHigh P s₀ i = true) :
    i ≤ base ∧ 0 < val s₀ ∧ MassDistance.outerHi (val s₀) (val i) ≤ p*Plan.gap d := by
  simp only [Frame.outsideHigh,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,pos he.1.2,((grid s₀).outerHi he.1.1).le (hp.mul (h.gap hn)).signed he.2⟩

theorem Inside.width (hf : f.Valid d) (hw : Speed w) (hp : Hit P p) (ht : 0 < p)
    (hs : val s₀ ≤ p*Sweep.reach f) (he : S.outsideHigh P s₀ i = true)
    (hi : val i ≤ capLength d) (hu : p ≤ u) (hv : p ≤ v) :
    ∀ q ∈ uIcc u v, val i ≤ CutCost.widthEnd d f w q := by
  obtain ⟨_,hh,h₀⟩ := h.outside_high hn hp he
  exact ObservedCut.uniform_width hn hf hw ht ⟨nn _,hi⟩ hh hs h₀ hu hv

end Grid

end PeriodicFronts
