module
public import Solutions.ScaledTailTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotonicity of the final cost in the two radii
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {A₀ B₀ u₀ v₀ : ℝ}

def cost (q r a : ℝ) := q*(2-r/2)*a + 2*q*(2-r)*r + (1+q)*r^2

theorem cost_mono (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hq : ρ ≤ q)
    (hu : 0 ≤ u) (hr : u ≤ r) (he : r ≤ 1) :
    (2-r)*cost ρ u a ≤ (2-u)*cost q r a := by
  have hu' := hr.trans he
  have h₁ : 0 ≤ 2-u := by linarith only [hu']
  have h₂ : 0 ≤ 2-r := by linarith only [he]
  have hq' := hρ.trans hq
  have h₃ : cost ρ u a ≤ cost q u a := by
    have ht : 0 ≤ 2-u/2 := by linarith only [hu']
    apply add_le_add
    · exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq ht) ha)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq zero_le_two) h₁) hu)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hq) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h₃ h₂).trans ?_
  have hd := sub_nonneg.mpr hr
  have ht := mul_le_mul (sub_le_sub_left hr 2) (pow_le_pow_left₀ hu hr 2) (sq_nonneg _) h₁
  unfold cost
  linarith only [mul_nonneg hd (mul_nonneg hq' ha),
    mul_nonneg (mul_nonneg (mul_nonneg hq' h₁) h₂) hd,
    mul_le_mul_of_nonneg_left ht (add_nonneg zero_le_one hq')]

theorem cost_upper (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hq : ρ ≤ q)
    (hu : 0 ≤ u) (hr : u ≤ r) (he : r ≤ 1)
    (hp : 8*(2-u)*x^2 ≤ cost ρ u a)
    (ht : cost q r a ≤ 8*(2-r)*T^2) (hT : 0 ≤ T) : x ≤ T := by
  apply le_of_sq_le_sq _ hT
  have ht₁ : 0 < 2-u := by linarith only [hr,he]
  have ht₂ : 0 < 2-r := by linarith only [he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*(2-u)*(2-r))
  linarith only [cost_mono ha hρ hq hu hr he,
    mul_le_mul_of_nonneg_left hp ht₂.le,mul_le_mul_of_nonneg_left ht ht₁.le]

end ScaledTail

end PeriodicFronts
