module
public import Solutions.EdgeEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Only a small part of the exterior cost can be lost at the boundary
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem current_zero (hr : Regular f w) :
    (∫ x in Ico (f.z sLow) 1, current d f w x) = 0 := by
  have hz := hf.level low_band
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.2
    (fun _ hx => potential_deriv hn hr ⟨hz.1.trans_lt hx.1,hx.2⟩)
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.2.le).mpr
      (current_int hn hf hw hr)) (potential_left d hf hw) (potential_right hf hw d)
  rw [intervalIntegral.integral_of_le hz.2.le,← integral_Ico_eq_integral_Ioc,sub_self] at he
  exact he

theorem boundary_lower (hr : Regular f w) :
    let b := TrialFlow.trial d f w
    (-(2/75*capLength d)) * b.No^2 ≤ b.boundary := by
  have hi := edge_int hn hf hw hr
  have hj := (outside_int hn hf hw hr).const_mul (2/75*capLength d)
  have he := setIntegral_mono_on (current_int hn hf hw hr) (hi.add hj) measurableSet_Ico
    (fun _ hx => current_le hn hf hw hx)
  simp only [Pi.add_apply] at he
  rw [current_zero hn hf hw hr,integral_add hi hj,integral_const_mul,← outside_square hn hf hw] at he
  dsimp only
  rw [neg_mul]
  exact neg_le_iff_add_nonneg.mpr he

end EdgeGain

end PeriodicFronts
