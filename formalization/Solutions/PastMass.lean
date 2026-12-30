module
public import Solutions.StrongObstruction
public import Solutions.PulseMass
public import Solutions.StrictContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cumulative differences from both ends of the physical line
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

def primitiveGap (p q : X d) (x : ℝ) := 4*(cumulative p x-cumulative q x)

theorem gap_zero (p q : X d) :
    primitiveGap p q 0 = observe (base p)-observe (base q) := by
  rw [primitiveGap,cumulative_zero,cumulative_zero]
  ring

theorem cumulative_left (p q : X d) (x : ℝ) :
    cumulative p x - cumulative q x = ∫ z in Iic x, deltaN p q z := by
  have hi : Integrable (deltaN p q) := difference_integrable _ _
  have h₀ : (∫ z in Iic (0:ℝ), deltaN p q z) = (observe (base p)-observe (base q))/4 := by
    rw [integral_Iic_eq_integral_Iio,observe,observe,← mul_sub,← integral_sub
      (observe_integrable (base p)) (observe_integrable (base q))]
    unfold deltaN
    ring
  have he := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic 0))
    (hi.integrableOn (s := Iic x))
  rw [h₀] at he
  rw [cumulative,cumulative,add_sub_add_comm,anchored,anchored,
    ← intervalIntegral.integral_sub (Pulse.int_density _ _ _) (Pulse.int_density _ _ _)]
  unfold deltaN at he ⊢
  linarith only [he]

theorem cumulative_right (p q : X d) (x : ℝ) :
    cumulative p x - cumulative q x = -(∫ z in Ioi x, deltaN p q z) := by
  have hi : Integrable (deltaN p q) := difference_integrable _ _
  have hm : (∫ z, deltaN p q z) = 0 := (mass_gap (base p) (base q)).2.trans (sub_self _)
  have hh := integral_add_compl (s := Iic x) measurableSet_Iic hi
  rw [compl_Iic,hm] at hh
  rw [cumulative_left]
  exact eq_neg_of_add_eq_zero_left hh

theorem primitive_bound (p q : X d) (x : ℝ) :
    |primitiveGap p q x| ≤ 4*dist p q := by
  rw [primitiveGap,cumulative_left,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    ((setIntegral_le_integral (density_gap p q) (Eventually.of_forall fun _ => abs_nonneg _)).trans
      (mass_part (p := p) (q := q) (EventuallyEq.refl _ _)))) (by norm_num)

end PastFlow

end Attract

end PeriodicFronts
