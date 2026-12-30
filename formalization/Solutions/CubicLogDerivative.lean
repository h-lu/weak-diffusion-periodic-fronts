module
public import Solutions.CubicLogEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A nonnegative derivative dominating the weighted variation at every interior point
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

def cumulativeRate (w : ℝ → ℝ) (t : ℝ) :=
  logWeight t * nMinus w t + (envelope t - (W w 0-W w t))/(2*t)

theorem deriv_logWeight (ht : 0 < t) : HasDerivAt logWeight (-(1/(2*t))) t := by
  have hd := (hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id' t) ht.ne'
  exact ((hd.log (by dsimp; positivity)).div_const 2).congr_deriv
    (by dsimp; field_simp <;> ring)

theorem deriv_bend (ht : 0 < t) : HasDerivAt bend (bend t / (2*t)) t := by
  have hp := Real.sqrt_pos.mpr ht
  apply ((Real.hasDerivAt_sqrt ht.ne').const_mul (972/1000)).congr_deriv
  unfold bend
  field_simp
  nlinarith only [Real.sq_sqrt ht.le]

theorem deriv_correction (ht : 0 < t) :
    HasDerivAt correction (envelope t / (2*t)) t := by
  have hn := bend_nn t
  have hl := ((deriv_bend ht).const_add 1).log (by dsimp; positivity)
  have hr := ((hasDerivAt_id' t).const_mul (61/1000)).div_const 2
  apply ((hl.const_mul (38/100)).fun_sub hr).congr_deriv
  dsimp only [envelope]
  field_simp

namespace Cut
variable (h : Cut w c)
include h

theorem deriv_cumulative (ht : t ∈ Ioo 0 c) :
    HasDerivAt (cumulative w) (cumulativeRate w t) t := by
  have hd : HasDerivAt (fun x => W w 0 - W w x) (nMinus w t) t := by
    rw [h.minus_before ht]
    exact (deriv_W h.speed ⟨ht.1,ht.2.trans h.in_unit.2⟩).const_sub _
  apply (((deriv_logWeight ht.1).fun_mul hd).fun_add (deriv_correction ht.1)).congr_deriv
  dsimp only [cumulativeRate]
  ring

theorem weight_le (ht : t ∈ Ioo 0 c) :
    logWeight t * nMinus w t ≤ cumulativeRate w t := by
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,(ht.2.trans h.in_unit.2).le⟩
  exact le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (decrement_le h.speed hi)) (mul_nonneg (by norm_num) ht.1.le))

theorem rate_nn (ht : t ∈ Ioo 0 c) : 0 ≤ cumulativeRate w t :=
  (mul_nonneg (logWeight_nn ⟨ht.1,ht.2.trans h.in_unit.2⟩) (nMinus_nonneg w t)).trans
    (h.weight_le ht)

end Cut

end Cubic

end PeriodicFronts
