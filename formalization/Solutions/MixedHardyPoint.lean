module
public import Solutions.UpperIntegrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single completion for the first and second moments of a pressure variation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MixedHardy
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U D E : ℝ → ℝ}
def expense (a t : ℝ) := |t|+a*t^2

def flux (U D : ℝ → ℝ) (x : ℝ) := 2*(1-x)*U x*D x-U x^2

theorem point (ha : 0 ≤ a) (hl : 0 ≤ l) (hx : x ≤ 1)
    (h : ((1-x)*D x)^2 ≤ E x) :
    2*l*((1-x)*|D x| + a*(U x^2 + flux U D x)) ≤
      l^2*E x + 1 + 4*a*expense a (U x) := by
  have hh : U x*D x ≤ |U x| * |D x| := (le_abs_self _).trans_eq (abs_mul _ _)
  have hu := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ l*a*(1-x) from mul_nonneg (mul_nonneg hl ha) (sub_nonneg.mpr hx))
  have he := sq_nonneg (l*((1-x)*|D x|) - (1+2*a*|U x|))
  rw [sub_sq,mul_pow,mul_pow,add_sq,mul_pow,sq_abs,sq_abs] at he
  rw [expense,flux]
  linarith only [hu,he,mul_le_mul_of_nonneg_left h (sq_nonneg l)]

theorem flux_rate (h : HasDerivAt U (D x) x) :
    HasDerivAt (fun y => (1-y)*U y^2) (flux U D x) x := by
  refine (((hasDerivAt_id' x).const_sub 1).fun_mul (h.pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,flux]
  ring

theorem flux_cont (hu : ContinuousOn U (Icc z x)) (hd : ContinuousOn D (Icc z x)) :
    ContinuousOn (flux U D) (Icc z x) :=
  (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hu).mul hd).sub
    (hu.pow 2)

theorem flux_sign (hx : x ∈ Ico z 1) (hz : U z = 0)
    (h : ∀ t ∈ Icc z x, HasDerivAt U (D t) t) (hd : ContinuousOn D (Icc z x)) :
    0 ≤ ∫ y in Ioc z x, flux U D y := by
  have hu : ContinuousOn U (Icc z x) := fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => (1-y)*U y^2) hx.1
    ((continuousOn_const.sub continuousOn_id).mul (hu.pow 2))
    (fun _ ht => flux_rate (h _ (Ioo_subset_Icc_self ht)))
    ((flux_cont hu hd).intervalIntegrable_of_Icc hx.1)
  rw [intervalIntegral.integral_of_le hx.1,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg _)

end MixedHardy

end PeriodicFronts
