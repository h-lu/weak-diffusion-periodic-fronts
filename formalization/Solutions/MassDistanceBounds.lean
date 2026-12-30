module
public import Solutions.MassDistancePolynomials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise bounds on the difference between two content integrands
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MassDistance
open TrialFlow EndGap Stationary JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw
theorem product_range (hx : x ∈ levels) (hp : 0 < p) :
    let u := p*B x*Sweep.reach f
    1-u*upper u ≤ p*B x*velocity f w x p ∧ p*B x*velocity f w x p ≤ 1-u*lower u := by
  have h := levels_open hx
  have hi := mul_pos (mul_pos hp (B_pos h)) (Sweep.reach_pos hf)
  refine ⟨(residual_le hi).trans (Sweep.product_bounds hf hw h hp).1,?_⟩
  exact le_of_mul_le_mul_right ((ShellBound.product hf hw h hp).trans (lower_poly hi.le))
    (pow_pos (ShellBound.poly_pos hi.le) 2)

theorem density_range (hx : x ∈ levels) (hp : 0 < p) :
    let s := p*Sweep.reach f
    s*lower (s*B x) ≤ density f w p x ∧ density f w p x ≤ s*upper (s*B x) := by
  have hb := B_pos (levels_open hx)
  obtain ⟨hl,hu⟩ := product_range hf hw hx hp
  rw [mul_right_comm p (B x) (Sweep.reach f)] at hl hu
  dsimp only
  rw [density]
  constructor
  · apply le_of_mul_le_mul_left _ hb
    rw [mul_sub,mul_one_div_cancel hb.ne']
    linarith only [hu]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sub,mul_one_div_cancel hb.ne']
  linarith only [hl]

end MassDistance

end PeriodicFronts
