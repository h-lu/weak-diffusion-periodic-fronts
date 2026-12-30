module
public import Solutions.GridUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Excluding a peak throughout a three dimensional frame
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

structure Box where
  exterior : Exterior
  center : CenterFloor
  balanced : LocalTest
  below : Lower
  above : Upper

def Box.ok (A : Box) (S : Frame) :=
  A.exterior.ok S && A.center.ok S &&
  A.balanced.balanceOK S A.exterior.norm A.center.price &&
  A.below.ok S A.exterior.norm A.center.price &&
  A.above.ok S A.exterior.norm A.center.price

theorem Box.exclude {A : Box} (he : A.ok S = true) : Excluded S := by
  simp only [Box.ok,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨ht,hc⟩,hb⟩,hl⟩,hu⟩ := he
  have hn := certify_norm ht
  exact branches (A.balanced.noBalance hn hc hb)
    (A.below.noLower hn hc hl) (A.above.noUpper hn hc hu)

end Grid

end PeriodicFronts
