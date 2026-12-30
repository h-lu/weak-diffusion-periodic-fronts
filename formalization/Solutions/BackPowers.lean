module
public import Solutions.BackUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic and cubic decay in the scaled pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace BackDecay
open TrialFlow Sweep Cubic
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem scale_lower (hx : x ∈ openLevels) (hp : 0 < p) :
    let g := p * B x * Sweep.reach f
    g * ShellBound.poly g ^ 2 ≤ Sweep.reach f / velocity f w x p := by
  dsimp only
  rw [le_div_iff₀ (velocity_pos hf hw hx hp)]
  linarith only [mul_le_mul_of_nonneg_right (ShellBound.product hf hw hx hp) (reach_pos hf).le]

theorem price_test (hx : x ∈ openLevels) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : let g := p * B x * Sweep.reach f
          (105/1000*(a+b))^2 ≤ (629/1000*b)^2 * (1+4/125*(g * ShellBound.poly g ^ 2))) :
    let v := velocity f w x p
    a * back f w v (fun _ => 1) ≤ b * weight f w v := by
  have hv := velocity_pos hf hw hx hp
  refine (mul_le_mul_of_nonneg_left (EndGap.back_le_early hf hw hv) ha).trans
    (charge_test hf hw hv ha hb ?_)
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (scale_lower hf hw hx hp) (by norm_num)))
    (sq_nonneg _))

theorem back_quadratic (hx : x ∈ openLevels) (hp : 0 < p) :
    let v := velocity f w x p
    (p * B x * Sweep.reach f)^2 * back f w v (fun _ => 1) ≤ 27/10 * weight f w v :=
  price_test hf hw hx hp (sq_nonneg _) (by norm_num)
    (quadratic_test (mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)).le)

theorem back_cubic (hx : x ∈ openLevels) (hp : 0 < p) :
    let v := velocity f w x p
    (p * B x * Sweep.reach f)^3 * back f w v (fun _ => 1) ≤ 27 * weight f w v := by
  have hh := mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)
  exact price_test hf hw hx hp (pow_nonneg hh.le 3) (by norm_num) (cubic_test hh.le)

end BackDecay

end PeriodicFronts
