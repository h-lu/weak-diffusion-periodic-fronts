module
public import Solutions.ObservedWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit bound on the full mean-deviation coefficient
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

def radiusSq (z b : ℝ) := (4*b^3 + (z-b)^3*(6-(z-b))) / (12*B b)

theorem left_integral (b : ℝ) :
    (∫ x in (0:ℝ)..b, x^2/B b) = b^3/(3*B b) := by
  have hd (x : ℝ) : HasDerivAt (fun t => t^3/(3*B b)) (x^2/B b) x := by
    refine (((hasDerivAt_id' x).pow 3).div_const _).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub]
    ring
  have hc : Continuous (fun x : ℝ => x^2/B b) := (continuous_id'.pow 2).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 b)]
  simp

theorem variance_le (hz : z ∈ levels) (hb : b ∈ Icc 0 z) :
    variance z b ≤ radiusSq z b := by
  have h := shorter hz hb
  have hc : Continuous (fun x : ℝ => x^2/B b) := (continuous_id'.pow 2).div_const _
  have h₁ := intervalIntegral.integral_mono_on hb.1
    (price_int (F := fun x => x) continuousOn_id le_rfl h.2 hb.1)
    (hc.intervalIntegrable 0 b) (fun _ hx => left_weight h hx)
  have h₂ := intervalIntegral.integral_mono_on hb.2
    (price_int (F := fun x => z-x) (continuousOn_const.sub continuousOn_id) hb.1 hz.2 hb.2)
    ((envelope_cont b z).intervalIntegrable b z) (fun _ hx => right_weight hz hb hx)
  rw [left_integral] at h₁
  rw [right_integral] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by rw [radiusSq]; ring)

theorem high_le (hn : Near d) (hf : f.Valid d) : f.z sHigh ≤ 39/100 := by
  have hi := Reset.crossing_scale hf hn (right_mem_Icc.mpr zero_le_one)
  rw [Reset.Z_one,one_mul,B] at hi
  by_contra! h
  linarith only [h,hi,sq_nonneg (f.z sHigh - 39/100)]

theorem radius_bound (hz : z ∈ levels) (hb : b ∈ Icc 0 z) (h : b ≤ 39/100) :
    radiusSq z b ≤ (5/12)*z^2 := by
  have hp := B_pos (levels_open (shorter hz hb))
  rw [radiusSq,div_le_iff₀ (by positivity),B]
  have hi : 4*b ≤ 5*(1-b^2) := by
    linarith only [h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 39/100+b by linarith only [hb.1])]
  have hj : (z-b)*(6-(z-b)) ≤ 5*(1-b^2) := by
    have he := mul_nonneg (sub_nonneg.mpr hz.2.le)
      (show 0 ≤ 5-z+2*b by linarith only [hz.2,hb.1])
    linarith only [he,mul_nonneg hb.1 (sub_nonneg.mpr h),hb.1]
  have he := mul_nonneg hp.le (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))
  rw [B] at he
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg b),
    mul_le_mul_of_nonneg_right hj (sq_nonneg (z-b)),he]

end ObservedMean

end PeriodicFronts
