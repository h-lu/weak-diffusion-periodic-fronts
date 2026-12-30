module
public import Solutions.StrongFirst
public import Solutions.ReturnObstruction
public import Solutions.PhysicalReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Reduction to excluding uniform backward histories of the actual solutions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

variable {W : Window}

def NoHistories (d : ℝ) :=
  ∀ W : Window, Small fun ε η => ∀ (hε : 0 < ε) (hη : 0 < η),
    ∀ Φ : ℝ → X d, ∀ T, FirstReturn W ε η Φ T → Equipped ε η Φ T →
      ¬Obstruction (edgeRate ε Φ T) T (evolveX hε hη) Φ

theorem first_bounds_of_no_histories (hs : floorS d < sLow) (hh : NoHistories d) :
    FirstBounds d := by
  intro W
  refine (((first_flight hs W).and (equipped_small hs W)).and (hh W)).imp ?_
  intro ε η _ _ h hε hη Φ T hp
  obtain ⟨V,δ,hf⟩ := h.1.1 hε hη Φ T hp
  exact hf.bounds (physical_flow d hε hη) hp (h.2 hε hη Φ T hp (h.1.2 _ _ hp))

theorem reduce_to_histories (hn : NearRigidityGoal)
    (hh : ∀ d : ℝ, floorS d < sLow → NoHistories d) : Classification ∧ Stability :=
  physical_reduction hn fun d hs => first_bounds_of_no_histories hs (hh d hs)

end Attract

end PeriodicFronts
