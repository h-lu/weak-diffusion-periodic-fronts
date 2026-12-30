module
public import Solutions.ShellCapProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the reciprocal square of an affine function on a closed interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem secant_pos (ha : 0 < u + v * a) (hb : 0 < u + v * b) (hx : x ∈ Icc a b) :
    0 < u + v*x := by
  rcases le_total 0 v with h|h
  · exact ha.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 h))
  exact hb.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left hx.2 h))

theorem integral_upper {F : ℝ → ℝ} (hab : a ≤ b) (ha : 0 < u + v*a) (hb : 0 < u + v*b)
    (hi : IntervalIntegrable F volume a b)
    (hh : ∀ x ∈ Icc a b, F x * (u + v*x)^2 ≤ 1) :
    (∫ x in a..b, F x) ≤ (b-a) / ((u+v*a)*(u+v*b)) := by
  let H := fun x => (x-a) / ((u+v*a)*(u+v*x))
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt H (1/(u+v*x)^2) x := by
    have ht := secant_pos ha hb hx
    refine (((hasDerivAt_id' x).sub_const a).div
      ((((hasDerivAt_id' x).const_mul v).const_add u).const_mul (u+v*a))
      (mul_pos ha ht).ne').congr_deriv ?_
    field_simp
    ring
  have hj : IntervalIntegrable (fun x => 1/(u+v*x)^2) volume a b :=
    (continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id' _))).pow 2) (fun _ hx => (pow_pos (secant_pos ha hb hx) 2).ne')
    ).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_mono_on hab hi hj (fun x hx =>
    (le_div_iff₀ (pow_pos (secant_pos ha hb hx) 2)).mpr (hh x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) hj] at he
  simpa only [H,sub_self,zero_div,sub_zero] using he

end ShellBound

end PeriodicFronts
