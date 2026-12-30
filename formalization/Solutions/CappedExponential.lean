module
public import Solutions.CappedMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exponential norm controls every bounded physical weight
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

def mass (ν : ℝ) (p q : X d) (z : ℝ) := exponential d ν z * |deltaN p q z|

theorem exp_cont (d ν : ℝ) : Continuous (exponential d ν) := by unfold exponential; fun_prop
theorem exp_positive (d ν z : ℝ) : 0 < exponential d ν z := exp_pos _

theorem mass_meas (ν : ℝ) (p q : X d) : Measurable (mass ν p q) :=
  (exp_cont d ν).measurable.mul
    (continuous_abs.measurable.comp ((density_measurable (base p)).sub (density_measurable (base q))))

theorem mass_nonneg (ν : ℝ) (p q : X d) (z : ℝ) : 0 ≤ mass ν p q z :=
  mul_nonneg (exp_positive _ _ _).le (abs_nonneg _)

theorem finite_iff (ν : ℝ) (p q : X d) :
    weighted (exponential d ν) p q < ⊤ ↔ Integrable (mass ν p q) :=
  weighted_finite (exp_cont _ _).measurable (fun _ => (exp_positive _ _ _).le) _ _

theorem physical_value (hw : weighted (exponential d ν) p q < ⊤) :
    (weighted (exponential d ν) p q).toReal = hDist p q + ∫ z, mass ν p q z :=
  weighted_value (exp_cont _ _).measurable (fun _ => (exp_positive _ _ _).le) _ _ hw

theorem le_value (hν : 0 ≤ ν) (hw : weighted (exponential d ν) p q < ⊤) :
    dist p q ≤ (weighted (exponential d ν) p q).toReal := by
  rw [dist_as_sum,physical_value hw]
  refine add_le_add le_rfl (integral_mono (density_gap p q) ((finite_iff _ _ _).mp hw)
    fun z => le_mul_of_one_le_left (abs_nonneg _) ?_)
  exact Real.one_le_exp_iff.mpr (mul_nonneg hν (abs_nonneg _))

theorem envelope_value (hw : weighted (exponential d ν) p q < ⊤) (γ t : ℝ) :
    envelope ν γ t p q ≤ exp (-(γ*t)) * (weighted (exponential d ν) p q).toReal := by
  rw [physical_value hw,envelope,mul_add,neg_mul,← integral_const_mul]
  refine add_le_add le_rfl (integral_mono (tail_integrable _ _ _ _ _)
    (((finite_iff _ _ _).mp hw).const_mul _) ?_)
  intro z
  dsimp only [tail,mass,exponential]
  rw [← mul_assoc,← exp_add,add_comm (-(γ*t)),← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)

theorem gapAt_value (hν : 0 ≤ ν) (hw : weighted (exponential d ν) p q < ⊤) (r : ℝ) :
    gapAt ν r p q ≤ exp (-r) * (2*(weighted (exponential d ν) p q).toReal) := by
  have he := (gapAt_le_envelope hν 1 r p q).trans
    (mul_le_mul_of_nonneg_left (envelope_value hw 1 r) (by norm_num))
  rw [one_mul,mul_left_comm] at he
  exact he

end Attract

end PeriodicFronts
