module
public import Solutions.PowerHardySmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided control of energy and the truncation error in the reciprocal
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {ε : ℝ}

theorem smooth_le (hε : 0 < ε) (hx : x ≤ 1) : smooth ε x ≤ 1 :=
  (smooth_mem hε _).2.trans (max_le hx zero_le_one)

theorem one_le_divisor (hl : 1 ≤ l) (hx : x ≤ 1) : 1 ≤ l-(l-1)*x := by
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hl) hx]

theorem smooth_charge (hε : 0 < ε) (hl : 1 ≤ l) (hx : x ≤ 1)
    (hf : (l-(l-1)*x)*u ≤ max x 0) :
    (l-(l-1)*smooth ε x)*(u-l*ε) ≤ max (smooth ε x) 0 := by
  have hi := one_le_divisor hl hx
  have hj := one_le_divisor hl (smooth_le hε hx)
  have hp := zero_le_one.trans hl
  have hh : u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (divisor hl hx)
    rw [mul_one]
    exact hf.trans ((max_le hx zero_le_one).trans hi)
  rcases le_total x 0 with h|h
  · rw [max_eq_right h] at hf
    have ha := nonpos_of_mul_nonpos_right hf (divisor hl hx)
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hj)
      (sub_nonpos.mpr (ha.trans (mul_nonneg hp hε.le)))).trans (le_max_right _ _)
  have he := smooth_error hε x
  have hs := (smooth_mem hε x).2
  rw [max_eq_left h] at he hs hf
  refine le_trans ?_ (le_max_left _ _)
  have h₁ := mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hs)) hh
  linarith only [h₁,hf,mul_le_mul_of_nonneg_left he hp,
    mul_le_mul_of_nonneg_right hj (mul_nonneg hp hε.le)]

theorem smooth_energy (hε : 0 < ε) (ht : τ ∈ Icc (0:ℝ) 1) (hx : x ≤ 1)
    (he : 0 ≤ v) (hv : 0 < x → ((1-y)*s)^2 ≤ (1-τ*x)*v) :
    ((1-y)*(rate ε x*s))^2 ≤ (1-τ*smooth ε x)*v := by
  rcases le_or_gt x 0 with h|h
  · simp only [rate_zero ε h,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (factor ht (smooth_le hε hx)) he
  have hr := rate_mem hε x
  have hs := (smooth_mem hε x).2
  rw [max_eq_left h.le] at hs
  rw [mul_left_comm,mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ hr.1 hr.2)).trans ((hv h).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs ht.1) _) he

end PowerHardy

end PeriodicFronts
