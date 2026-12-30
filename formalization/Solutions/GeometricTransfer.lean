module
public import Solutions.GeometricEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Converting the two quadratic inequalities into a pressure jump bound
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem transfer (hx : 0 < x) (hC : 0 < C) (hp : 0 < p) (hr : 0 < r)
    (hH : 0 < H) (ha : 0 < a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hv : 0 ≤ v)
    (hc : a^2*u^2*r*p ≤ b*l^2)
    (he : H*x^3*(1/C)^2*l^2 ≤ 4*r*T*v^2)
    (ht : T ≤ M*p) (hs : 4*b*M*C^2 ≤ H*x^3*a^2*k^2) :
    u ≤ k*v := by
  have hi : H*x^3*l^2 ≤ 4*r*T*v^2*C^2 := by
    have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg C)
    have h₂ : (1/C)^2*C^2 = 1 := by rw [← mul_pow,div_mul_cancel₀ _ hC.ne',one_pow]
    linarith only [h₁,congrArg (· * (H*x^3*l^2)) h₂]
  have hj : H*x^3*a^2*u^2*r*p ≤ 4*b*M*C^2*(r*p*v^2) := by
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ H*x^3),
      mul_le_mul_of_nonneg_left hi hb,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ b*r*v^2*C^2)]
  apply le_of_sq_le_sq _ (mul_nonneg hk hv)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < H*x^3*a^2*r*p)
  linarith only [hj,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ r*p*v^2)]

open LongRange PowerHardy

theorem upper_jump (h : Recur.Peak d w G)
    (hp : center d (G 0) w < TrialFlow.project d (G 0) w)
    (ha : 0 < a) (ha' : a ≤ (1+pivot d (G 0) w)*scaledMass d)
    (ht : 0 < t) (ht' : t ≤ 1 + (1/4-center d (G 0) w*tariff (G 0))*
      ((1-pivot d (G 0) w)+(1-(G 0).z sLow)))
    (hb : t ≤ 2*b) (hb' : 1-pivot d (G 0) w ≤ 2*(1+pivot d (G 0) w)*(b-1))
    (hu : FitWidth d (G 0) (1/Ceiling.scaled d) (TrialFlow.project d (G 0) w) τ T u v)
    (hH : 0 < H)
    (hx : Test (TrialFlow.project d (G 0) w/(1/Ceiling.scaled d)) τ H
      (normalized d (G 0) w))
    (hm : T ≤ M*(TrialFlow.project d (G 0) w*gap d)) (hk : 0 ≤ k)
    (hs : 4*b*M*(Ceiling.scaled d)^2 ≤ H*(1+(G 0).z sLow)^3*(t*a)^2*k^2) :
    jump d (G 0) w ≤ k*(TrialFlow.trial d (G 0) w).No := by
  have hf := h.occurs.1 0
  have hz := hf.level low_band
  exact transfer (add_pos_of_pos_of_nonneg one_pos hz.1) (Ceiling.scaled_pos h.near.low)
    (mul_pos (project_pos hf h.speed) h.near.1) (sub_pos.mpr hz.2) hH (mul_pos ht ha)
    (by linarith only [ht,hb] : 0 ≤ b) hk (CutCost.No_nonneg _ _ _)
    (square h.near hf h.speed hp ha.le ha' ht.le ht' hb hb') (energy h hp hu hx) hm hs

end GeometricLoss

end PeriodicFronts
