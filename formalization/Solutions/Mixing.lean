module
public import Solutions.MixConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted mixing of the reset equation on finite intervals with clock changes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

/-- The constants in Lemma 8.1 are chosen before all time and solution data.
The proof uses the centered potential, a quadratic estimate in stretched
coordinates, and a smoothed absolute value at the prescribed exponent. -/
theorem mixing_goal : Plan.MixingGoal := by
  intro α hα k K hk hK
  obtain ⟨R⟩ := Mix.envelope_exists hα hk hK
  obtain ⟨D⟩ := Mix.scales_exist hk hK
  refine ⟨Mix.prefactor R D,R.γ,Mix.prefactor_pos R D,R.decay,?_⟩
  intro l r hl a g j hg
  obtain ⟨F,_,rfl,rfl⟩ := Mix.of_reset hα hk hK hl hg
  exact Mix.convolution R D F (right_mem_Icc.mpr hl.le)

end PeriodicFronts
