module
public import Solutions.ShareRational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From the trial shell inequality to the share at each pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem from_product (hx : 0 < x) (h₁ : 0 ≤ x-1+b) (h₂ : b * poly x^2 ≤ 1) :
    b * (x-1+b) ≤ x * average x x := by
  have hu := mul_nonneg (sub_nonneg.mpr h₂)
    (add_nonneg (mul_nonneg h₁ (sq_nonneg (poly x))) zero_le_one)
  have hi : b * (x-1+b) * poly x^4 ≤ (x-1)*poly x^2+1 := by
    linarith only [hu]
  apply le_of_mul_le_mul_right _ (pow_pos (poly_pos hx.le) 4)
  apply le_trans hi
  rw [average,← sq,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (denom_pos hx.le) 2)]
  linarith only [algebra hx.le]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem share_identity (hx : x ∈ openLevels) (hp : 0 < p) :
    (p * B x * reach f) * share f w (velocity f w x p) =
      (p * B x * velocity f w x p) * (p * B x * reach f - 1 + p * B x * velocity f w x p) := by
  have hd := reach_pos hf
  rw [share_formula hf hw (velocity_pos hf hw hx hp),gain,mean_velocity hf hw hx hp]
  field_simp
  ring

theorem at_pressure (hx : x ∈ openLevels) (hp : 0 < p) :
    share f w (velocity f w x p) ≤ average (p * B x * reach f) (p * B x * reach f) := by
  have hg := mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)
  apply le_of_mul_le_mul_left _ hg
  rw [share_identity hf hw hx hp]
  apply from_product hg _ (ShellBound.product hf hw hx hp)
  linarith only [product_support hf hw hx hp,hg]

end ShareBound

end PeriodicFronts
