module
public import Solutions.LongPriceSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Algebra for the exterior quadratic estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem absorb (hh : 0 < H) (hd : 0 ≤ x) (hn : 0 ≤ y)
    (he : H^2 ≤ r*y^2) (hr : r*x^2 ≤ 9*H^2) : x ≤ 3*y := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg x),
    mul_le_mul_of_nonneg_right hr (sq_nonneg y)]

theorem linear_cost (hp : 0 < p) (hg : 0 < δ) (hl : 0 < l)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 ≤ t) (hH : 0 ≤ H)
    (hH' : H ≤ p*l)
    (hr' : r ≤ k*p*δ) (ht' : t ≤ b)
    (hd : δ*x ≤ a*l) (hd' : δ*x^2 ≤ u*l) :
    (r+4*t*H)*δ*x^2 ≤ (k*a^2+4*b*u)*p*l^2 := by
  have hk := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (hr.trans hr') hg) hp
  have he := pow_le_pow_left₀ (mul_nonneg hg.le hx) hd 2
  have hu := mul_le_mul ht' hH' hH (ht.trans ht')
  linarith only [mul_le_mul_of_nonneg_right hr' (mul_nonneg hg.le (sq_nonneg x)),
    mul_le_mul_of_nonneg_left he (mul_nonneg hk hp.le),
    mul_le_mul hu hd' (mul_nonneg hg.le (sq_nonneg x))
      (mul_nonneg (ht.trans ht') (mul_nonneg hp.le hl.le))]

theorem quadratic_cost (hp : 0 < p) (hg : 0 < δ) (hl : 0 < l)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (h₁ : 99/100*p*l ≤ H) (h₂ : H ≤ p*l)
    (hr' : r ≤ k*p*δ) (ht' : t ≤ b)
    (hx : 0 ≤ x) (hd : δ*x ≤ a*l) (hd' : δ*x^2 ≤ u*l)
    (hc : 0 ≤ c) (hv : v ≤ c*p*δ) (hw : c*(k*a^2+4*b*u) ≤ 9*(99/100)^2) :
    ((r+4*t*H)*v)*x^2 ≤ 9*H^2 := by
  have hi : 0 < 99/100*p*l := by positivity
  have hh := hi.le.trans h₁
  have he := linear_cost hp hg hl hx hr ht hh h₂ hr' ht' hd hd'
  linarith only [mul_le_mul_of_nonneg_left hv
      (show 0 ≤ (r+4*t*H)*x^2 by positivity),
    mul_le_mul_of_nonneg_left he (mul_nonneg hc hp.le),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (p*l)),pow_le_pow_left₀ hi.le h₁ 2]

end LongRange

end PeriodicFronts
