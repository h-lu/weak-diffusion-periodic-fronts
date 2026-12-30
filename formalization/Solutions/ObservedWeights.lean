module
public import Solutions.ObservedDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial envelopes for the position-dependent mean bound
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

def envelope (b z x : ℝ) :=
  (z-b) * (z-x) * (1-(x-b)/2) / B b

theorem left_weight (hb : b ∈ levels) (hx : x ∈ Icc 0 b) :
    x^2 / B x ≤ x^2 / B b := by
  have hm : B b ≤ B x := by
    unfold B
    exact sub_le_sub_left (pow_le_pow_left₀ hx.1 hx.2 2) _
  exact div_le_div_of_nonneg_left (sq_nonneg _) (B_pos (levels_open hb)) hm

theorem right_weight (hz : z ∈ levels) (hb : b ∈ Icc 0 z) (hx : x ∈ Icc b z) :
    (z-x)^2 / B x ≤ envelope b z x := by
  have h₁ : x ∈ levels := ⟨hb.1.trans hx.1,hx.2.trans_lt hz.2⟩
  have h₂ := shorter hz hb
  have hd : (z-x)*(1-b) ≤ (z-b)*(1-x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hz.2.le)]
  have he : 1+b ≤ (1-(x-b)/2)*(1+x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h₁.2.le)]
  have hv := mul_le_mul hd he (by linarith only [hb.1])
    (mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr h₁.2.le))
  rw [envelope,div_le_div_iff₀ (B_pos (levels_open h₁)) (B_pos (levels_open h₂)),
    B_split,B_split]
  linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx.2)]

def antiderivative (b z x : ℝ) :=
  (z-b)*((z-b)*(x-b) - (2+z-b)*(x-b)^2/4 + (x-b)^3/6) / B b

theorem envelope_deriv (b z x : ℝ) :
    HasDerivAt (antiderivative b z) (envelope b z x) x := by
  have h := (hasDerivAt_id' x).sub_const b
  refine (((((h.const_mul (z-b)).fun_sub
    (((h.pow 2).const_mul (2+z-b)).div_const 4)).fun_add
      ((h.pow 3).div_const 6)).const_mul (z-b)).div_const (B b)).congr_deriv ?_
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,envelope]
  ring

theorem envelope_cont (b z : ℝ) : Continuous (envelope b z) :=
  (((continuous_const.mul (continuous_const.sub continuous_id')).mul
    (continuous_const.sub ((continuous_id'.sub continuous_const).div_const 2))).div_const _)

theorem right_integral (b z : ℝ) :
    (∫ x in b..z, envelope b z x) = (z-b)^3*(6-(z-b))/(12*B b) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => envelope_deriv b z x) ((envelope_cont b z).intervalIntegrable b z)]
  rw [antiderivative,antiderivative]
  ring

end ObservedMean

end PeriodicFronts
