module
public import Solutions.ResponsePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing both positive denominators from the spatial estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def d1 (p q : ℝ) := 33/100*(p+q)
def d2 (p q : ℝ) := (33/100)^2*p*q + 231/4000*(p^2+q^2)
def d3 (p q : ℝ) := 33/100*(231/4000)*p*q*(p+q)
def d4 (p q : ℝ) := (231/4000)^2*p^2*q^2

def c0 (a b : ℝ) := a+b-21/40
def c1 (p q a b : ℝ) := (a+b)*d1 p q - b - 21/40*(7/40)*(p+q)
def c2 (p q a b : ℝ) := (a+b)*d2 p q - b*d1 p q
def c3 (p q a b : ℝ) := (a+b)*d3 p q - b*d2 p q
def c4 (p q a b : ℝ) := (a+b)*d4 p q - b*d3 p q
def c5 (p q b : ℝ) := -b*d4 p q

def residual (p q a b x : ℝ) :=
  value (c0 a b) (c1 p q a b) (c2 p q a b) (c3 p q a b) (c4 p q a b) (c5 p q b) x

def Tests (p q a b l : ℝ) :=
  0 ≤ residual p q a b l ∧ 0 ≤ residual p q a b 1 ∧
    Positive (c2 p q a b) (c3 p q a b) (c4 p q a b) (c5 p q b) l

theorem expansion (p q a b x : ℝ) :
    residual p q a b x =
      (a+b*(1-x))*(denom (p*x)*denom (q*x)) - (21/40)*(1+7/40*(p*x+q*x)) := by
  unfold residual value c0 c1 c2 c3 c4 c5 d1 d2 d3 d4 denom
  ring

theorem Tests.upper (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l ∈ Ico (0:ℝ) 1)
    (h : Tests p q a b l) (hx : x ∈ Icc l 1) :
    ShareBound.average (p*x) (q*x) ≤ a+b*(1-x) := by
  have hn := hl.1.trans hx.1
  have hi : 0 ≤ residual p q a b x :=
    positive _ _ _ _ _ _ hl hx h.1 h.2.1 h.2.2
  rw [expansion] at hi
  rw [ShareBound.average,div_le_iff₀ (mul_pos (ShareBound.denom_pos (mul_nonneg hp hn))
    (ShareBound.denom_pos (mul_nonneg hq hn)))]
  exact sub_nonneg.mp hi

end ResponseChord

end PeriodicFronts
