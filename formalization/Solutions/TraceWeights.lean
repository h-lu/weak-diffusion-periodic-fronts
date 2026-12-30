module
public import Solutions.TraceCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided estimates for both positive pieces of the signed response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Sweep
variable {F : ℝ → ℝ}

def posRate (H X A : ℝ) := H*(A+(1-A)*(23/548)) + X*A*(255/525)

def negRate (H X A : ℝ) := H*((1-A)/5) + X*(1-A)*(255/525)

theorem good_bound (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hs : s ∈ band) :
    good f w v s ≤ share f w v :=
  max_le (sub_le_self _ (profile_unit hf hv hs).1) (share_bounds hf hw hv).1

theorem bad_bound (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hs : s ∈ band) :
    bad f w v s ≤ 1-share f w v :=
  max_le (sub_le_sub (profile_unit hf hv hs).2 le_rfl)
    (by linarith only [(share_bounds hf hw hv).2])

theorem charge_scale (hX : 0 ≤ X) (ha : 0 ≤ a) (hC : 0 ≤ C) (hl : 525/1000 < M) :
    a*X*C * (255/1000) ≤ a*(X*C*(255/525))*M := by
  linarith only [mul_le_mul_of_nonneg_left hl.le (show 0 ≤ a*X*C by positivity)]

variable (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
include hf hv

theorem Limits.back_cost (h : Limits F b H X) (hw : Speed w) (hH : 0 ≤ H) (hX : 0 ≤ X) :
    back f w v F ≤ b*negRate H X (share f w v) * weight f w v := by
  have hh : 0 ≤ 1-share f w v := by linarith only [(share_bounds hf hw hv).2]
  have hi := h.early_cost hw hX (bad_cont hf hv w) (fun _ _ => le_max_right _ _)
    hh (fun _ hs => bad_bound hf hw hv hs)
  have hj := mul_le_mul_of_nonneg_left (back_estimate hf hw hv) (mul_nonneg h.pos hH)
  simp only [back,mul_one] at hj
  unfold back negRate
  linarith only [hi,hj,charge_scale hX h.pos hh (weight_lower hf hw hv)]

include hc

theorem Limits.front_cost (h : Limits F a H X) (hH : 0 ≤ H) (hX : 0 ≤ X) :
    front f w v c F ≤ a*posRate H X (share f w v) * weight f w v := by
  have hw := hc.speed
  have hh := (share_bounds hf hw hv).1
  have h₁ := mul_le_mul_of_nonneg_left h.top
    (mul_nonneg (show 0 ≤ Cubic.W w c by linarith only [hc.positive]) hh)
  have h₂ := h.late_cost hw (Sweep.profile_cont hf hv) (fun _ hs => (profile_unit hf hv hs).1)
  have h₃ := h.early_cost hw hX (good_cont hf hv w) (fun _ _ => le_max_right _ _)
    hh (fun _ hs => good_bound hf hw hv hs)
  have hj := mul_le_mul_of_nonneg_left (front_estimate hf hv hc) (mul_nonneg h.pos hH)
  simp only [front,mul_one] at hj
  unfold front posRate
  linarith only [h₁,h₂,h₃,hj,charge_scale hX h.pos hh (weight_lower hf hw hv)]

end TraceCost

end PeriodicFronts
