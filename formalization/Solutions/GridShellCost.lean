module
public import Solutions.GridShellBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The last scalar inequality in the exterior norm test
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
variable {K : ShellData} {P₀ P₁ P₂ : Band} {i₀ r₀ u₀ v₀ : ℕ}

def costOK (P R Q T : Band) : Bool :=
  (P*(2-R.scale 1 2)*Q + 2*P*(2-R)*R + (1+P)*(R*R)).le (8*(2-R)*(T*T))

theorem cost_ok (hp : Hit P ρ) (hr : Hit R r) (hq : Hit Q a) (ht : Hit P₁ T)
    (he : R.hi ≤ base) (hc : costOK P R Q P₁ = true) :
    ScaledTail.cost ρ r a ≤ 8*(2-r)*T^2 := by
  have ha := hr.twice_sub he
  have hh := hr.quot 2
  rw [Nat.cast_ofNat] at hh
  have hb := (numeral 2).sub hh (by linarith only [hr.2,(closed he).2])
  have h₁ := (hp.mul hb).mul hq
  have h₂ := (((numeral 2).mul hp).mul ha).mul hr
  have h₃ := (exact_one.add hp).mul hr.sq
  exact ((h₁.add h₂).add h₃).le (((numeral 8).mul ha).mul ht.sq) hc

structure Exterior where
  data : ShellData
  inward : ℕ
  outward : ℕ
  norm : ℕ

def Exterior.testOne (E : Exterior) (S : Frame) : Bool :=
  quadraticOK (atGrid E.data.large) (atGrid E.data.shell.inward) (frac 77 200)
    (atGrid S.cap.lo) (atGrid S.radius.hi) (atGrid E.inward)

def Exterior.testTwo (E : Exterior) (S : Frame) : Bool :=
  quadraticOK (atGrid E.data.small) (atGrid E.data.shell.outward) 1
    (atGrid S.cap.lo) (atGrid S.radius.hi) (atGrid E.outward)

def Exterior.ok (E : Exterior) (S : Frame) : Bool :=
  decide (0 < S.cap.lo ∧ S.radius.hi ≤ base) &&
    E.data.ok S && E.testOne S && E.testTwo S &&
    costOK (atGrid S.cap.hi) (atGrid S.radius.hi)
      (atGrid E.inward+atGrid E.outward) (atGrid E.norm)

end Grid

end PeriodicFronts
