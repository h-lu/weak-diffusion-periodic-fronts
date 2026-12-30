module
public import Solutions.OuterBranches
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square-root estimates at the lower fold

For x = -E > 0 the sigmoid sensor is S + c log(1+exp(-k x))/x.
The square root of its excess above the lower fold has a small Lipschitz
constant on x ≥ a, uniformly even when S coincides with the fold.
-/

@[expose] public noncomputable section
namespace PeriodicFronts.Scalar
open Set Real
set_option autoImplicit false
variable {a x y t S c k : ℝ}

def tailLog (t : ℝ) := log (1 + exp (-t))

def tailFactor (t : ℝ) := tailLog t + t * exp (-t) / (1 + exp (-t))

theorem tailLog_pos (t : ℝ) : 0 < tailLog t :=
  Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))

theorem tailLog_le (ht : 0 ≤ t) : tailLog t ≤ exp (-t) ∧ exp (-t) ≤ 1 :=
  ⟨by simpa [tailLog] using Real.log_le_sub_one_of_pos (show 0 < 1 + exp (-t) by positivity),
   Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

theorem tailFactor_sq (ht : 0 ≤ t) : tailFactor t ^ 2 ≤ 20 * tailLog t := by
  let u := exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have h₁ : u ≤ 1 := (tailLog_le ht).2
  have h₂ : u ≤ 2 * tailLog t := by
    have h : u/(1+u) ≤ tailLog t := by
      rw [show u/(1+u) = 1-(1+u)⁻¹ by field_simp; ring]
      exact Real.one_sub_inv_le_log_of_pos (by positivity)
    have hi : u/2 ≤ u/(1+u) := div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)
    linarith
  have h₃ : t^2 * u ≤ 4 := by
    unfold u
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
      show exp t = exp (t/2)^2 by rw [sq,← exp_add,add_halves]]
    nlinarith [Real.add_one_le_exp (t/2)]
  have h₄ : tailFactor t ≤ u + t*u :=
    add_le_add (tailLog_le ht).1 (div_le_self (by positivity) (by linarith))
  have h₅ : 0 ≤ tailFactor t :=
    add_nonneg (tailLog_pos _).le (by positivity)
  refine (pow_le_pow_left₀ h₅ h₄ 2).trans ?_
  linarith only [sq_nonneg (u-t*u),mul_le_mul_of_nonneg_right h₃ hu.le,
    mul_le_of_le_one_right hu.le h₁,h₂]

def reading (S c k x : ℝ) := S + c * tailLog (k*x) / x

theorem reading_gt (hc : 0 < c) (hx : 0 < x) : S < reading S c k x :=
  lt_add_of_pos_right _ (div_pos (mul_pos hc (tailLog_pos _)) hx)

theorem reading_small (hc : 0 < c) (hk : 0 ≤ k) (hx : 0 < x) :
    reading S c k x ≤ S + c / x := by
  have he := tailLog_le (mul_nonneg hk hx.le)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hc.le (he.1.trans he.2)) hx.le)

theorem reading_deriv (S c k : ℝ) (hx : 0 < x) :
    HasDerivAt (reading S c k) (-c * tailFactor (k*x) / x^2) x := by
  have hd := hasDerivAt_id' x
  have he := ((((hd.const_mul k).fun_neg.exp.const_add 1).log
    (by positivity)).const_mul c).fun_div hd hx.ne'
  refine (he.const_add S).congr_deriv ?_
  unfold tailFactor tailLog
  ring

theorem reading_sq (hS : sLow ≤ S) (hc : 0 < c) (hk : 0 ≤ k)
    (hx : 0 < x) (hx' : 5*c < x^3) :
    (-c * tailFactor (k*x) / x^2)^2 < 4 * (reading S c k x - sLow) := by
  refine lt_of_lt_of_le (b := 4 * (c * tailLog (k*x) / x)) ?_
    (by unfold reading; linarith)
  rw [div_pow,div_lt_iff₀ (by positivity)]
  rw [show 4 * (c * tailLog (k*x) / x) * (x^2)^2 =
    c * (4*x^3 * tailLog (k*x)) by field_simp]
  have h := mul_lt_mul_of_pos_right hx' (tailLog_pos (k*x))
  have hh := mul_le_mul_of_nonneg_left (tailFactor_sq (mul_nonneg hk hx.le)) hc.le
  rw [mul_pow,neg_sq,pow_two c,mul_assoc]
  apply mul_lt_mul_of_pos_left _ hc
  linarith only [h,hh]

def readingRoot (S c k x : ℝ) := √(reading S c k x - sLow)

theorem readingRoot_deriv (hS : sLow ≤ S) (hc : 0 < c) (hk : 0 ≤ k)
    (hx : 0 < x) (hx' : 5*c < x^3) :
    DifferentiableAt ℝ (readingRoot S c k) x ∧ |deriv (readingRoot S c k) x| < 1 := by
  have hp := sub_pos.mpr (hS.trans_lt (reading_gt (k := k) hc hx))
  have he := ((reading_deriv S c k hx).sub_const sLow).sqrt hp.ne'
  refine ⟨he.differentiableAt,?_⟩
  unfold readingRoot
  rw [he.deriv,abs_div,abs_of_pos (by positivity : 0 < 2*√(reading S c k x-sLow)),
    div_lt_one (by positivity)]
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp.le]
  convert reading_sq hS hc hk hx hx' using 1
  norm_num

theorem readingRoot_lip (hS : sLow ≤ S) (hc : 0 < c) (hk : 0 ≤ k)
    (hx : 0 < x) (hx' : 5*c < x^3) (hy : x < y) :
    |readingRoot S c k y - readingRoot S c k x| < y-x := by
  have hd := fun z (hz : x ≤ z) => readingRoot_deriv hS hc hk (hx.trans_le hz)
    (hx'.trans_le (pow_le_pow_left₀ hx.le hz 3))
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hy
    (fun z hz => (hd z hz.1).1.continuousAt.continuousWithinAt)
    (fun z hz => (hd z hz.1.le).1.hasDerivAt)
  have hi := (hd z hz.1.le).2
  rwa [he,abs_div,abs_of_pos (sub_pos.mpr hy),div_lt_one (sub_pos.mpr hy)] at hi

end PeriodicFronts.Scalar
