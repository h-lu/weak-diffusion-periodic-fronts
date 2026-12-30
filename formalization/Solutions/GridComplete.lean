module
public import Solutions.GridRange101

/-!
# Rigidity, classification and stability from the full cap cover

A positive entropy maximum would have its cap length in [1/100000, 99/100].
The interval endpoints below use units of 1/100000. At each join either closed
interval suffices for the shared endpoint.
-/

public section
namespace PeriodicFronts
open Plan
set_option autoImplicit false

namespace Grid

/-- The subdivisions meet at exact integer endpoints. Each exclusion covers the
whole closed real interval between its endpoints. -/
theorem cap_cover : EmptyCap ⟨point 1, point 99000⟩ := by
  have h₁ : EmptyCap ⟨point 1, point 21000⟩ :=
    join_cap
      (join_cap
        (join_cap cap_1_120 cap_120_1000)
        (join_cap cap_1000_3100 (join_cap cap_3100_6800 cap_6800_9500)))
      (join_cap
        (join_cap cap_9500_12000 (join_cap cap_12000_14500 cap_14500_16500))
        (join_cap cap_16500_18000 (join_cap cap_18000_19500 cap_19500_21000)))
  have h₂ : EmptyCap ⟨point 21000, point 40000⟩ :=
    join_cap
      (join_cap
        (join_cap cap_21000_22000 (join_cap cap_22000_23000 cap_23000_24000))
        (join_cap cap_24000_25000 (join_cap cap_25000_26000 cap_26000_27000)))
      (join_cap
        (join_cap cap_27000_28000 (join_cap cap_28000_30000 cap_30000_32000))
        (join_cap
          (join_cap cap_32000_34000 cap_34000_36000)
          (join_cap cap_36000_38000 cap_38000_40000)))
  have h₃ : EmptyCap ⟨point 40000, point 60000⟩ :=
    join_cap
      (join_cap
        (join_cap cap_40000_42000 cap_42000_44000)
        (join_cap cap_44000_46000 cap_46000_48000))
      (join_cap
        (join_cap cap_48000_50000 cap_50000_53000)
        (join_cap cap_53000_56000 cap_56000_60000))
  have h₄ : EmptyCap ⟨point 60000, point 99000⟩ :=
    join_cap
      (join_cap cap_60000_65000 cap_65000_70000)
      (join_cap cap_70000_80000 (join_cap cap_80000_90000 cap_90000_99000))
  exact join_cap (join_cap h₁ h₂) (join_cap h₃ h₄)

/-- Every candidate positive maximum lies in the covered interval. -/
theorem exclude_all_peaks (d : ℝ) (w : ℝ → ℝ) (G : ℝ → Shape) : ¬ Recur.Peak d w G :=
  fun h => cap_cover h (peak_radii h).1

/-- Realized complete limits in the near regime are rigid. -/
theorem near_rigidity : NearRigidityGoal :=
  Recur.near_iff_no_peak.mpr exclude_all_peaks

/-- Combine rigidity with the return estimates in the two mass regimes. -/
theorem complete : Classification ∧ Stability :=
  Attract.PastFlow.Gauge.reduce_to_near near_rigidity

end Grid
end PeriodicFronts
