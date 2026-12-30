module
public import Solutions.EndConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A positive lower bound on the scaled velocity at bounded pressure argument
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

/-- The bound is used only at pressures for which the scaled argument is bounded. -/
def multiplier (t : ℝ) := 2 * exp (2*t)

theorem multiplier_pos (t : ℝ) : 0 < multiplier t := by unfold multiplier; positivity

theorem multiplier_one (ht : 0 ≤ t) : 1 ≤ multiplier t := by
  unfold multiplier
  linarith only [Real.add_one_le_exp (2*t),ht]

theorem exp_bound (hq : 0 < q) (ht : q ≤ t) :
    exp (548/525*q)-1 ≤ multiplier t * q := by
  let r := 548/525*q
  have hr : 0 < r := by unfold r; positivity
  have ha := Real.add_one_le_exp (-r)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos r)] at ha
  have hh : r ≤ 2*q := by unfold r; linarith only [hq]
  have he := Real.exp_le_exp.mpr (show r ≤ 2*t by linarith only [hh,ht])
  change exp r-1 ≤ 2 * exp (2*t) * q
  linarith only [ha,mul_le_mul hh he (exp_pos r).le (by positivity)]

theorem product_floor (hq : 0 < q) (ht : q ≤ t) :
    1 ≤ multiplier t * Sweep.productLo q := by
  have he : 0 < exp (548/525*q)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (multiplier_pos t).le)
  rw [← mul_div_assoc,le_div_iff₀ he,one_mul]
  exact exp_bound hq ht

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem scaled_floor (hp : 0 < p) (hx : x ∈ levels) (ht : p * B x * 4 ≤ t) :
    1 ≤ multiplier t * (p * B x * velocity f w x p) := by
  have hv := mul_pos hp (B_pos (levels_open hx))
  have hq := mul_pos hv (Sweep.reach_pos hf)
  have hh := (mul_le_mul_of_nonneg_left (reach_le hn hf) hv.le).trans ht
  exact (product_floor hq hh).trans (mul_le_mul_of_nonneg_left
    (Sweep.product_bounds hf hw (levels_open hx) hp).1 (multiplier_pos t).le)

end EndGap

end PeriodicFronts
