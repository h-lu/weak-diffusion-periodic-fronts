module
public import Solutions.TwinExclusion
public import Solutions.TruePeriod
public import Solutions.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A fixed-test criterion for the turn uniqueness target
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

open Coupling
variable {A : Family d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ}

open Reset
variable {F : Shape} {w v : ℝ → ℝ} {H : Coupling d} {N : ℕ → ℤ} {R : ℝ → ℝ}

theorem unique_of_tests (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F)
    (ht : WeakTurns d F w) (W V : Window) :
    Small fun ε η => ∀ Y Z : ℝ → X d, Alternating W ε η Y → Alternating V ε η Z →
      SameOrbit Y Z :=
  unique_of_noFamily hs (no_family_of_tests hs hw hf ht) W V

theorem turn_of_tests (h : ∀ d : ℝ, floorS d < sLow →
    ∀ w : ℝ → ℝ, Speed w → ∀ F : Shape, Anchor d w F → WeakTurns d F w) :
    TurnUniquenessGoal := by
  intro d hs
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨F,hF⟩ := anchor_goal d hs w hw
  exact unique_of_tests hs hw hF (h d hs w hw F hF)

end Twin

end PeriodicFronts
