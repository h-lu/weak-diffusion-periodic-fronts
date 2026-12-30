module
public import Solutions.ObservedParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted square on each side of the observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open Stationary Green TrialFlow TraceCost AnchorError
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

theorem bridge (hx : x ∈ levels) (r l v m : ℝ) :
    2*r*l*(m*|v|) ≤ r^2*(m^2/B x) + l^2*(B x*v^2) := by
  have hp := B_pos (levels_open hx)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm (B x) (r^2),mul_div_cancel₀ _ hp.ne']
  have h := sq_nonneg (r*m-l*B x*|v|)
  rw [sub_sq,mul_pow,mul_pow (_ * B x),sq_abs] at h
  linarith only [h]

theorem price_cont (hc : ContinuousOn F levels) :
    ContinuousOn (fun x => F x^2/B x) levels :=
  (hc.pow 2).div B_cont.continuousOn (fun _ hx => (B_pos (levels_open hx)).ne')

theorem price_int (hc : ContinuousOn F levels) (ha : 0 ≤ a) (hb : b < 1) (hab : a ≤ b) :
    IntervalIntegrable (fun x => F x^2/B x) volume a b :=
  ((price_cont hc).mono (show Icc a b ⊆ levels from fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb⟩)).intervalIntegrable_of_Icc hab

theorem side (hu : Smooth U) (hc : ContinuousOn F levels) (ha : 0 ≤ a) (hb : b < 1)
    (hab : a ≤ b) (r l : ℝ) :
    2*r*l*(∫ x in a..b, F x*|deriv U x|) ≤
      r^2*(∫ x in a..b, F x^2/B x) + l^2*(∫ x in a..b, gradient U x) := by
  have hs : Icc a b ⊆ levels := fun _ hy => ⟨ha.trans hy.1,hy.2.trans_lt hb⟩
  have hi := ((hc.mul hu.diff.cont.abs).mono hs).intervalIntegrable_of_Icc (μ := volume) hab
  have hj := price_int hc ha hb hab
  have hk := ((gradient_cont hu).mono hs).intervalIntegrable_of_Icc (μ := volume) hab
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hj.const_mul _) (hk.const_mul _)]
  exact intervalIntegral.integral_mono_on hab (hi.const_mul _)
    ((hj.const_mul _).add (hk.const_mul _)) fun x hx => bridge (hs hx) r l _ _

theorem discriminate (hx : 0 ≤ x) (hc : 0 ≤ C)
    (he : ∀ r l : ℝ, 0 ≤ r → 0 ≤ l → 2*r*l*x ≤ r^2*C + l^2*m) :
    x^2 ≤ C*m := by
  rcases hc.eq_or_lt with h|h
  · have hm : 0 ≤ m := by linarith only [he 0 1 le_rfl zero_le_one]
    have hv := he (m+1) x (by positivity) hx
    rw [← h] at hv ⊢
    linarith only [hv,mul_nonneg hm (sq_nonneg x)]
  apply le_of_mul_le_mul_left _ h
  linarith only [he x C hx hc]

end ObservedMean

end PeriodicFronts
