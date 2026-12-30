module
public import Solutions.SweepMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A linear lower support for the trial velocity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem tangent (hv : 0 < v) (q : ℝ) :
    2*q-q^2*(v + avg f w (disp f)) ≤ mean f w 1 v := by
  have h := avg_le (F := fun s => (-q^2)*disp f s + (2*q-q^2*v)) hf hw
    ((continuousOn_const.mul (disp_cont hf)).add continuousOn_const)
    (recip_cont hf zero_le_one hv) (fun s hs => ?_)
  · rw [avg_affine hf hw (disp_cont hf)] at h
    exact le_trans (by ring_nf; exact le_rfl) h
  rw [recip,one_mul,le_div_iff₀ (trial_den hf hv hs)]
  linarith only [sq_nonneg (q*(v+disp f s)-1)]

theorem jensen (hv : 0 < v) (hq : 0 < q) (he : mean f w 1 v = q) :
    1/q - avg f w (disp f) ≤ v := by
  have hh := tangent hf hw hv q
  rw [he] at hh
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  apply le_of_mul_le_mul_left _ hq
  linarith only [hh]

theorem velocity_support (hx : x ∈ openLevels) (hp : 0 < p) :
    1/(p*B x) - 52191/100000*reach f ≤ velocity f w x p :=
  (sub_le_sub_left (avg_disp hf hw) _).trans (jensen hf hw (velocity_pos hf hw hx hp)
    (mul_pos hp (B_pos hx)) (mean_velocity hf hw hx hp))

theorem product_support (hx : x ∈ openLevels) (hp : 0 < p) :
    1 - 52191/100000*(p*B x*reach f) ≤ p*B x*velocity f w x p := by
  have hc := mul_pos hp (B_pos hx)
  have he := mul_le_mul_of_nonneg_left (velocity_support hf hw hx hp) hc.le
  rw [mul_sub,mul_one_div_cancel hc.ne'] at he
  linarith only [he]

end Sweep

end PeriodicFronts
