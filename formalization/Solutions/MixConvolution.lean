module
public import Solutions.MixMassLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both terms of the weighted norm and the exact exponential convolution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

def prefactor (R : Envelope α k K) (D : Scales k K) := Kato.factor R D + D.point R

theorem prefactor_pos (R : Envelope α k K) (D : Scales k K) :
    0 < prefactor R D := add_pos (Kato.factor_pos R D) (D.point_pos R)

theorem size_decay (R : Envelope α k K) (D : Scales k K) (F : Flow α k K l r)
    (ht : t ∈ Icc l r) :
    clock R.γ l t*levelSize α (F.g t) ≤ prefactor R D*F.budget R.γ t := by
  change clock R.γ l t*(mass α (F.g t)+sSup (levelSup α (F.g t) '' levels)) ≤ _
  rw [prefactor,add_mul,mul_add]
  exact add_le_add (Kato.mass_decay R D F ht) (D.sup_le R F ht)

theorem remove_clock (γ l t : ℝ) : exp (-γ*(t-l))*clock γ l t = 1 := by
  rw [clock,← Real.exp_add,show -γ*(t-l)+γ*(t-l) = 0 by ring,Real.exp_zero]

theorem Flow.budget_split (F : Flow α k K l r) (γ : ℝ) (ht : l ≤ t) :
    exp (-γ*(t-l))*F.budget γ t = exp (-γ*(t-l))*levelSize α (F.g l) +
      ∫ u in Icc l t, exp (-γ*(t-u))*levelSize α (F.j u) := by
  rw [budget,credit,intervalIntegral.integral_of_le ht,integral_Icc_eq_integral_Ioc,
    mul_add,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun u => ?_)
  dsimp only
  rw [input,J,clock,← mul_assoc,← Real.exp_add]
  rw [show -γ*(t-l)+γ*(u-l) = -γ*(t-u) by ring]

theorem convolution (R : Envelope α k K) (D : Scales k K) (F : Flow α k K l r)
    (ht : t ∈ Icc l r) :
    levelSize α (F.g t) ≤ prefactor R D*exp (-R.γ*(t-l))*levelSize α (F.g l) +
      prefactor R D*∫ u in Icc l t, exp (-R.γ*(t-u))*levelSize α (F.j u) := by
  have hh := mul_le_mul_of_nonneg_left (size_decay R D F ht) (Real.exp_pos (-R.γ*(t-l))).le
  rw [← mul_assoc,remove_clock,one_mul,mul_left_comm _ (prefactor R D),
    F.budget_split R.γ ht.1,mul_add,← mul_assoc] at hh
  exact hh

end Mix

end PeriodicFronts
