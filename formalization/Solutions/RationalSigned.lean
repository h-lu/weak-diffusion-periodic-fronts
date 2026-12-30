module
public import Solutions.RationalLate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Retaining the pressure decay in both signed costs
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def earlyRatio (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  early w (Sweep.profile f v)/weight f w v

variable {F : ℝ → ℝ} (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
include hf hv

theorem back_control (hw : Speed w) (h : Limits F a H 0) (hH : 0 ≤ H) :
    back f w v F ≤ a*H*((1-share f w v)*earlyRatio f w v)*weight f w v := by
  have hh : 0 ≤ 1-share f w v := by linarith only [(share_bounds hf hw hv).2]
  have hi := h.early_cost hw le_rfl (bad_cont hf hv w) (fun _ _ => le_max_right _ _)
    hh (fun _ hs => bad_bound hf hw hv hs)
  have hj := mul_le_mul_of_nonneg_left (BackDecay.back_charge hf hw hv) (mul_nonneg h.pos hH)
  simp only [back,mul_one,mul_zero,zero_mul,add_zero] at hi hj ⊢
  exact (hi.trans hj).trans_eq (by
    have := weight_pos hf hw hv
    unfold earlyRatio
    field_simp)

include hc

theorem front_control (h : Limits F a H 0) (hH : 0 ≤ H) (hx : 0 ≤ x)
    (hs : x*poly x^2 ≤ reach f/v) :
    front f w v c F ≤ a*H*(share f w v+(1-share f w v)*lateBound x)*weight f w v := by
  have hw := hc.speed
  have hh := (share_bounds hf hw hv).1
  have h₁ := mul_le_mul_of_nonneg_left h.top
    (mul_nonneg (show 0 ≤ Cubic.W w c by linarith only [hc.positive]) hh)
  have h₂ := h.late_cost hw (Sweep.profile_cont hf hv) (fun _ hs => (profile_unit hf hv hs).1)
  have h₃ := h.early_cost hw le_rfl (good_cont hf hv w) (fun _ _ => le_max_right _ _)
    hh (fun _ hs => good_bound hf hw hv hs)
  have hj := mul_le_mul_of_nonneg_left (front_bound hf hv hc hx hs) (mul_nonneg h.pos hH)
  simp only [front,mul_one,mul_zero,zero_mul,add_zero] at hj h₃ ⊢
  linarith only [h₁,h₂,h₃,hj]

omit hc in
theorem ratio_bound (hw : Speed w) (hs : x*poly x^2 ≤ reach f/v) :
    earlyRatio f w v ^ 2 * low x ≤ (1/5)^2 :=
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ 4/125 by norm_num))) (sq_nonneg _)).trans (BackDecay.early_decay hf hw hv)

end RationalResponse

end PeriodicFronts
