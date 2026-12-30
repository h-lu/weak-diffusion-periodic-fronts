module
public import Solutions.LowerLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A spatial secant for trial velocities and a linear majorant for its weighted increment
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace UpperPrice
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem chord (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    2*(1-y)*(1/B y - 1/B x) ≤ (y-x)/(1-x) := by
  have hu := sub_pos.mpr hx.2
  have hv := sub_pos.mpr hy.2
  have ha := add_pos_of_pos_of_nonneg one_pos hx.1
  have hb := add_pos_of_pos_of_nonneg one_pos hy.1
  rw [Green.B_split,Green.B_split]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hu.le hv.le)]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem inverse_identity (hx : x ∈ levels) (hp : 0 < p) :
    inverse f w 1 (p*B x) = velocity f w x p := by
  have he := mean_velocity hf hw (levels_open hx) hp
  rw [← he]
  exact recover hf hw (right_mem_Icc.mpr zero_le_one)
    (velocity_pos hf hw (levels_open hx) hp)

theorem spatial_secant (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hp : 0 < p) :
    p*(velocity f w y p - velocity f w x p) ≤ 1/B y - 1/B x := by
  have he := CutCost.inverse_secant hf hw (right_mem_Icc.mpr zero_le_one)
    (mul_pos hp (B_pos (levels_open hy))) (mul_le_mul_of_nonneg_left (B_anti hx hy hxy) hp.le)
  rw [inverse_identity hf hw hy hp,inverse_identity hf hw hx hp] at he
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  have hu := B_pos (levels_open hx)
  have hv := B_pos (levels_open hy)
  field_simp

theorem weighted_increment (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) (hp : 0 < p) :
    2*p*((1-y)*velocity f w y p - (1-y)*velocity f w x p) ≤
      (1-1/(1-x)*(1-y)) := by
  have hi := (mul_le_mul_of_nonneg_left (spatial_secant hf hw hx hy hxy hp)
    (mul_nonneg two_pos.le (sub_nonneg.mpr hy.2.le))).trans (chord hx hy hxy)
  rw [show 1-1/(1-x)*(1-y) = (y-x)/(1-x) by
    have := sub_pos.mpr hx.2
    field_simp
    ring]
  linarith only [hi]

end UpperPrice

end PeriodicFronts
