module
public import Solutions.TraceWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two signed trace constraints give a quadratic response bound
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

theorem coupled_bound (hT : 0 ≤ T) (hC : 0 ≤ C) (ha : a^2+b^2 ≤ T^2)
    (hb : p^2+q^2 ≤ C^2) : a*p+b*q ≤ C*T := by
  apply le_of_sq_le_sq _ (mul_nonneg hC hT)
  linarith only [sq_nonneg (a*q-b*p),mul_le_mul ha hb
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)]

theorem mix_upper (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
    (h : Limits F a H X) (h' : Limits (fun s => -F s) b H X)
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hT : 0 ≤ T) (hC : 0 ≤ C) (ha : a^2+b^2 ≤ T^2)
    (hb : posRate H X (share f w v)^2 + negRate H X (share f w v)^2 ≤ C^2) :
    front f w v c F - back f w v F ≤ C*T*weight f w v := by
  have hh := h'.back_cost hf hv hc.speed hH hX
  rw [back_negative] at hh
  linarith only [h.front_cost hf hv hc hH hX,hh,mul_le_mul_of_nonneg_right
    (coupled_bound hT hC ha hb) (weight_pos hf hc.speed hv).le]

theorem mix_abs (hf : f.Valid d) (hv : 0 < v) (hc : Cubic.Cut w c)
    (h : Limits F a H X) (h' : Limits (fun s => -F s) b H X)
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hT : 0 ≤ T) (hC : 0 ≤ C) (ha : a^2+b^2 ≤ T^2)
    (hb : posRate H X (share f w v)^2 + negRate H X (share f w v)^2 ≤ C^2) :
    |front f w v c F - back f w v F| ≤ C*T*weight f w v := by
  refine abs_le.mpr ⟨?_,mix_upper hf hv hc h h' hH hX hT hC ha hb⟩
  have hh := mix_upper hf hv hc h' (by simpa only [neg_neg] using h) hH hX hT hC
    (by rw [add_comm]; exact ha) hb
  rw [front_negative,back_negative] at hh
  linarith only [hh]

theorem rate_budget (hx : x ∈ Icc (0:ℝ) (525/1000)) :
    posRate (1178/1000) (216/1000) x ^ 2 + negRate (1178/1000) (216/1000) x ^ 2 ≤
      (345/1000 + 708/1000*x)^2 := by
  unfold posRate negRate
  linarith only [hx.1,hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

end TraceCost

end PeriodicFronts
