module
public import Solutions.RationalPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure decay on either orientation of the interval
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

theorem cont (hx : 0 < x) : ContinuousAt (fun t => factor t t) x := by
  have hi := blend_pos hx.le
  unfold factor blend at *
  fun_prop (disch := positivity)

theorem interval (hp : 0 < p) (he : p ≤ q) (hk : 0 < k) :
    IntervalIntegrable (fun t => factor (t*k) (t*k)) volume p q := by
  refine ContinuousOn.intervalIntegrable_of_Icc he ?_
  intro t ht
  have h : ContinuousAt (fun t => t*k) t := by fun_prop
  exact ((cont (mul_pos (hp.trans_le ht.1) hk)).comp (f := fun t => t*k) h).continuousWithinAt

theorem integral (hp : 0 < p) (he : p ≤ q) (hk : 0 < k) :
    (∫ t in p..q, factor (t*k) (t*k)) = (q-p)*factor (p*k) (q*k) := by
  let F := fun t => primitive (t*k) / k
  have hd (t : ℝ) (ht : t ∈ Icc p q) : HasDerivAt F (factor (t*k) (t*k)) t := by
    refine (((deriv (mul_pos (hp.trans_le ht.1) hk)).comp t
      ((hasDerivAt_id' t).mul_const k)).div_const k).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (interval hp he hk)]
  dsimp only [F]
  rw [← sub_div,difference (mul_pos hp hk).le (mul_pos (hp.trans_le he) hk).le]
  field_simp

theorem oriented {F : ℝ → ℝ} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hi : IntervalIntegrable F volume p q)
    (hs : ∀ t ∈ uIcc p q, |F t| ≤ C*factor (t*k) (t*k)) :
    |∫ t in p..q, F t| ≤ |q-p| * C * factor (p*k) (q*k) := by
  wlog he : p ≤ q generalizing p q
  · rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm,symmetric]
    exact this hq hp hi.symm (by rw [uIcc_comm]; exact hs) (le_of_not_ge he)
  rw [uIcc_of_le he] at hs
  apply (intervalIntegral.abs_integral_le_integral_abs he).trans
  apply le_trans (intervalIntegral.integral_mono_on he hi.abs ((interval hp he hk).const_mul C) hs)
  rw [intervalIntegral.integral_const_mul,integral hp he hk,abs_of_nonneg (sub_nonneg.mpr he)]
  exact le_of_eq (by ring)

end RationalResponse

end PeriodicFronts
