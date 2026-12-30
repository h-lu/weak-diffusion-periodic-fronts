module
public import Solutions.SharePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Averaging the pressure envelope over an arbitrary positive interval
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

theorem continuous_average (hx : 0 < x) : ContinuousAt (fun t => average t t) x := by
  have hi := denom_pos hx.le
  unfold average denom at *
  fun_prop (disch := positivity)

theorem integrable (hp : 0 < p) (he : p ≤ q) (hk : 0 < k) :
    IntervalIntegrable (fun t => average (t*k) (t*k)) volume p q := by
  refine ContinuousOn.intervalIntegrable_of_Icc he ?_
  intro t ht
  have h : ContinuousAt (fun t => t*k) t := by fun_prop
  exact ((continuous_average (mul_pos (hp.trans_le ht.1) hk)).comp (f := fun t => t*k) h).continuousWithinAt

theorem integrate (hp : 0 < p) (he : p ≤ q) (hk : 0 < k) :
    (∫ t in p..q, average (t*k) (t*k)) = (q-p)*average (p*k) (q*k) := by
  let F := fun t => primitive (t*k) / k
  have hd (t : ℝ) (ht : t ∈ Icc p q) : HasDerivAt F (average (t*k) (t*k)) t := by
    refine (((deriv_primitive (mul_pos (hp.trans_le ht.1) hk)).comp t
      ((hasDerivAt_id' t).mul_const k)).div_const k).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (integrable hp he hk)]
  dsimp only [F]
  rw [← sub_div,primitive_sub (mul_pos hp hk).le (mul_pos (hp.trans_le he) hk).le]
  field_simp

theorem majorize {F : ℝ → ℝ} (hp : 0 < p) (he : p ≤ q) (hk : 0 < k)
    (hi : IntervalIntegrable F volume p q)
    (hu : ∀ t ∈ Icc p q, F t ≤ a + b * average (t*k) (t*k)) :
    (∫ t in p..q, F t) ≤ (q-p)*(a + b * average (p*k) (q*k)) := by
  have hj := (integrable hp he hk).const_mul b
  have hc : IntervalIntegrable (fun _ => a) volume p q := intervalIntegrable_const
  apply le_trans (intervalIntegral.integral_mono_on he hi (hc.add hj) hu)
  rw [intervalIntegral.integral_add hc hj,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integrate hp he hk,smul_eq_mul]
  exact le_of_eq (by ring)

end ShareBound

end PeriodicFronts
