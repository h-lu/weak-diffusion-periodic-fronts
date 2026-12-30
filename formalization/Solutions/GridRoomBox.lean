module
public import Solutions.GridRoomCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Local exclusion with the strengthened lower estimate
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
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}
variable {D : LineTest} {width₀ : ℕ}

def Lower.alternate (A : Lower) (S : Frame) (n : ℕ) (U : Price) (o : ℕ) :=
  match A with
  | .check test => test.roomOK S n U o
  | .skip _ => false

theorem Lower.alternate_valid {A : Lower} (hn : Grid.Norm S (val n))
    (ha : F.ok S = true) (he : A.alternate S n F.price o = true) : NoLower S := by
  cases A with
  | skip _ => contradiction
  | check test => exact test.noLowerRoom hn ha he

def Box.test (A : Box) (S : Frame) (o : ℕ) :=
  if o = 0 then A.ok S else
    A.exterior.ok S && A.center.ok S &&
    A.balanced.balanceOK S A.exterior.norm A.center.price &&
    A.below.alternate S A.exterior.norm A.center.price o &&
    A.above.ok S A.exterior.norm A.center.price

theorem Box.checked {A : Box} (he : A.test S o = true) : Excluded S := by
  unfold Box.test at he
  split at he
  · exact A.exclude he
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨ht,hc⟩,hb⟩,hl⟩,hu⟩ := he
  have hn := certify_norm ht
  exact branches (A.balanced.noBalance hn hc hb)
    (A.below.alternate_valid hn hc hl) (A.above.noUpper hn hc hu)

end Grid

end PeriodicFronts
