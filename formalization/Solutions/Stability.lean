module
public import Statement
import Solutions.GridComplete

/-!
# Theorem 1.3 of Haibo Lu, *Mass thresholds and periodic fronts in a viscous
conservation law with relaxation feedback*

Frozen article 6eedca5, Definition 1.1. All integrals are Lebesgue integrals.
The stability estimates follow from the joint proof in GridComplete.
-/

public section
namespace PeriodicFronts
set_option autoImplicit false

/-- Theorem 1.3, with the existence of the flow and orbit required explicitly.
The rectangle can shrink relative to Theorem 1.2. Constants follow the parameters. -/
theorem theorem_1_3 :
  ∀ d : ℝ, floorS d < sLow → ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    ∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d, WellPosed ε η U ∧
      (∃ Φ : ℝ → X d, UniqueOrbit ε η Φ ∧ ∃ T : ℝ, LeastPeriod Φ T) ∧
      ∀ Φ : ℝ → X d, Orbit ε η Φ → StabilityClaims U Φ := by
  exact Grid.complete.2

end PeriodicFronts
