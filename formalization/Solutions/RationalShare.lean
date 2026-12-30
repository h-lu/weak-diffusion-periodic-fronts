module
public import Solutions.RationalEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The quartic majorant and its two endpoint costs
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem via_density (hx : 0 < x) (h₁ : 0 ≤ x-1+b) (h₂ : b * poly x^2 ≤ 1) :
    b * (x-1+b) ≤ x * major x := by
  have hu := mul_nonneg (sub_nonneg.mpr h₂)
    (add_nonneg (mul_nonneg h₁ (sq_nonneg (poly x))) zero_le_one)
  have hi : b*(x-1+b)*poly x^4 ≤ (x-1)*poly x^2+1 := by linarith only [hu]
  apply le_of_mul_le_mul_right _ (pow_pos (poly_pos hx.le) 4)
  apply le_trans hi
  rw [major,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le (growth_one hx.le))]
  linarith only [share_polynomial hx.le]

theorem at_pressure (hf : f.Valid d) (hw : Speed w) (hx : x ∈ openLevels) (hp : 0 < p) :
    share f w (velocity f w x p) ≤ major (p*B x*reach f) := by
  have hg := mul_pos (mul_pos hp (B_pos hx)) (reach_pos hf)
  apply le_of_mul_le_mul_left _ hg
  rw [ShareBound.share_identity hf hw hx hp]
  apply via_density hg _ (ShellBound.product hf hw hx hp)
  linarith only [product_support hf hw hx hp,hg]

theorem energy (hx : 0 ≤ x) :
    (21/20*major x)^2 + (1-major x)^2*((1/5)^2/low x) ≤ (14/25*factor x x)^2 := by
  have hg := zero_lt_one.trans_le (growth_one hx)
  have hb := blend_pos hx
  have hl := low_pos hx
  unfold major factor
  field_simp
  linarith only [energy_polynomial hx]

end RationalResponse

end PeriodicFronts
