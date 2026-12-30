module
public import Solutions.GaugeTurn
public import Solutions.EntropyGoal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The far range unconditionally and the reduction to nonlinear rigidity in the near range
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}

variable {A : ℕ → Sample d} {T U S : ℕ → ℝ} {σ : ℕ → ℕ} {N : ℕ → ℤ}
  {F : Shape} {w v R : ℝ → ℝ}


theorem first_bounds (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w F)
    (hr : RigidLimit d w F) : FirstBounds d :=
  first_bounds_of_no_histories hs (no_histories hs hw hf hr)

theorem far (hs : floorS d < sLow) (hq : 5/3 ≤ gap d) :
    ClassificationAt d ∧ ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
      ∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d, WellPosed ε η U ∧
        (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
        ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ := by
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨f,hf⟩ := anchor_goal d hs w hw
  have hb := first_bounds hs hw hf (far_comparison_goal d hs hq w hw f hf)
  have hit := far_first_hits hs hq
  obtain ⟨a,b,ha,hb',he⟩ := hit.joint hs hb
  refine ⟨hit.classify hs hb,a,b,ha,hb',?_⟩
  intro ε η hz
  obtain ⟨U,hu,_,_,_,hp⟩ := he ε η hz
  exact ⟨U,hu,hp⟩

theorem reduce_to_near (hn : NearRigidityGoal) : Classification ∧ Stability := by
  apply physical_reduction hn
  intro d hs
  obtain ⟨w,hw⟩ := outer_speed_exists
  obtain ⟨f,hf⟩ := anchor_goal d hs w hw
  exact first_bounds hs hw hf (rigid_limit_of_regions hn far_comparison_goal hs hw hf)

theorem reduce_to_form (hm : MassFormGoal) : Classification ∧ Stability :=
  reduce_to_near (near_rigidity_of_mass entropy_goal hm)

end Gauge

end PastFlow

end Attract

end PeriodicFronts
