module
public import Statement
import Solutions.GridComplete

/-!
# Theorem 1.2 of Haibo Lu, *Mass thresholds and periodic fronts in a viscous
conservation law with relaxation feedback*

Frozen article 6eedca5, Definition 1.1. All integrals are Lebesgue integrals.
The classification follows from the joint proof in GridComplete.
-/

public section
namespace PeriodicFronts
set_option autoImplicit false

/-- Theorem 1.2. For each fixed mass the two upper bounds precede both independently
varying parameters and all data. The limit is required only in the existence regime. -/
theorem theorem_1_2 :
  ∀ d : ℝ, ∃ εd ηd : ℝ, 0 < εd ∧ 0 < ηd ∧
    (∀ ε η : ℝ, InBox εd ηd ε η → ∃ U : Evolution d,
      WellPosed ε η U ∧ Counts d ε η ∧ Alternative ε η U ∧ OrbitProperties ε η U) ∧
    (floorS d < sLow → PeriodLimit d) := by
  exact Grid.complete.1

end PeriodicFronts
