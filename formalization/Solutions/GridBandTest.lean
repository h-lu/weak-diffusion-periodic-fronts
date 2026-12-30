module
public import Solutions.GridSignedOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integer comparisons for the homogeneous polynomial
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {L U S A₀ A₁ A₂ A₃ A₄ : Band} {d₀ d₁ d₂ d₃ d₄ : ℝ}

def lineTest (P Q L U A₀ A₁ A₂ A₃ A₄ : Band) : Bool :=
  L.le (P*A₀) && (4*L+U).le (P*A₁+Q*A₀) && (6*L+4*U).le (P*A₂+Q*A₁) &&
    (4*L+6*U).le (P*A₃+Q*A₂) && (L+4*U).le (P*A₄+Q*A₃) && U.le (Q*A₄)

theorem line_ok (hp : Hit P a) (hq : Hit Q b) (hl : Hit L u) (hu : Hit U v)
    (h₀ : Hit A₀ d₀) (h₁ : Hit A₁ d₁) (h₂ : Hit A₂ d₂)
    (h₃ : Hit A₃ d₃) (h₄ : Hit A₄ d₄)
    (h : lineTest P Q L U A₀ A₁ A₂ A₃ A₄ = true) :
    ResponseLine.Test a b u v d₀ d₁ d₂ d₃ d₄ := by
  simp only [lineTest,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨e₀,e₁⟩,e₂⟩,e₃⟩,e₄⟩,e₅⟩ := h
  exact ⟨hl.le (hp.mul h₀) e₀,
    (((numeral 4).mul hl).add hu).le ((hp.mul h₁).add (hq.mul h₀)) e₁,
    (((numeral 6).mul hl).add ((numeral 4).mul hu)).le ((hp.mul h₂).add (hq.mul h₁)) e₂,
    (((numeral 4).mul hl).add ((numeral 6).mul hu)).le ((hp.mul h₃).add (hq.mul h₂)) e₃,
    (hl.add ((numeral 4).mul hu)).le ((hp.mul h₄).add (hq.mul h₃)) e₄,
    hu.le (hq.mul h₄) e₅⟩

def Band.lead (P Q : Band) : Band := 1+frac 3 20*(P+Q)
def Band.blend (P : Band) : Band := 1+frac 11 40*P*(1+frac 3 20*P)
def Band.cross (P Q : Band) : Band := 2+frac 11 40*(P+Q+frac 3 10*P*Q)

theorem Hit.lead (hp : Hit P a) (hq : Hit Q b) : Hit (P.lead Q) (ResponseLine.lead a b) :=
  exact_one.add ((fraction 3 20).mul (hp.add hq))

theorem Hit.blend (hp : Hit P a) : Hit P.blend (RationalResponse.blend a) :=
  exact_one.add (((fraction 11 40).mul hp).mul (exact_one.add ((fraction 3 20).mul hp)))

theorem Hit.cross (hp : Hit P a) (hq : Hit Q b) : Hit (P.cross Q) (ResponseLine.cross a b) :=
  (numeral 2).add ((fraction 11 40).mul ((hp.add hq).add (((fraction 3 10).mul hp).mul hq)))

end Grid

end PeriodicFronts
