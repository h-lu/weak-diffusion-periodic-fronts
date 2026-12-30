module
public import Solutions.CostGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Drift extrema have incompatible observation gaps
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a b C w T σ : ℝ}

theorem slope_gap_algebra {D r s u L : ℝ} (hC : 0 < C) (hD : 0 < D) (hL : 0 < L)
    (hu : 0 < u) (hu' : u ≤ 1) (hr : r ∈ Icc (1/C) C) (hs : s ∈ Icc (1/C) C)
    (hg : s-r ≤ -D + L/u) :
    1/(u^2*r)-1/(u^2*s) ≤ -(D/C^2) + C^2*L/u^3 := by
  have hr' := (one_div_pos.mpr hC).trans_le hr.1
  have hs' := (one_div_pos.mpr hC).trans_le hs.1
  have hv := mul_le_mul hr.2 hs.2 hs'.le hC.le
  have h₀ := mul_le_mul hr.1 hs.1 (one_div_pos.mpr hC).le hr'.le
  have hl : 1 ≤ C^2*(r*s) := by
    rw [div_mul_div_comm,one_mul,div_le_iff₀ (mul_pos hC hC)] at h₀
    linarith only [h₀]
  have hh : u^2*(r*s) ≤ C^2 := by
    linarith only [hv,mul_le_of_le_one_left (mul_pos hr' hs').le
      (pow_le_one₀ hu.le hu' (n := 2))]
  have h₁ := mul_le_mul_of_nonneg_left hh (div_pos hD (sq_pos_of_pos hC)).le
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hC).ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hl (div_pos hL hu).le
  rw [mul_one] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < u^2*r*s by positivity)
  calc
    _ = s-r := by field_simp
    _ ≤ -D+L/u := hg
    _ ≤ -(D/C^2)*(u^2*(r*s)) + (L/u)*(C^2*(r*s)) := by linarith only [h₁,h₂]
    _ = _ := by field_simp

theorem via_ratio (p : X d) (hy : y ∈ openLevels) :
    stateV p y = 1/((arcWeight y)^2 * pressureRatio p y) := by
  rw [arcWeight_sq hy,pressureRatio,mul_div_cancel₀ _ (B_pos hy).ne',stateP_eq _ hy,
    one_div,one_div,inv_inv]

namespace MiddleBox

theorem slope_gap (h : MiddleBox ε η K a b C) (hw : FutureWindow ε η C (b-a) w T)
    (hp : p ∈ K) (hq : q ∈ K) (h₁ : scaledDrift ε p = b) (h₂ : scaledDrift ε q = a)
    (hy : y ∈ levels) :
    stateV p y - stateV q y ≤ -((b-a)/C^2) +
      C^2*(2*spreadCost C*w)/(arcWeight y)^3 := by
  have hi := levels_open hy
  have h₃ := (abs_le.mp (h.pin hw hp hi)).1
  have h₄ := (abs_le.mp (h.pin hw hq hi)).2
  have hl := spreadCost_pos h.pos
  have hh := hw.tol.1
  rw [via_ratio p hi,via_ratio q hi]
  apply slope_gap_algebra h.pos h.width (by positivity) (arcWeight_pos hi)
    (arcWeight_le _) (h.ratio hp hi) (h.ratio hq hi)
  rw [mul_assoc, mul_div_assoc]
  linarith only [h₁,h₂,h₃,h₄]

theorem gap_necessary (h : MiddleBox ε η K a b C)
    (hp : p ∈ K) (hq : q ∈ K) (h₁ : scaledDrift ε p = b) (h₂ : scaledDrift ε q = a)
    (hw : FutureWindow ε η C (b-a) (σ*(b-a)) T) :
    1/C^3 ≤ 2*ε+4*C^2*spreadCost C*σ := by
  have hh := h.observation_gap hp hq (fun _ hy => h.slope_gap hw hp hq h₁ h₂ hy)
  have ho := (abs_le.mp (h.oscillation hp hq)).1
  have hC := h.pos
  have hD := h.width
  have hσ := pos_of_mul_pos_left hw.tol.1 hD.le
  have hl := spreadCost_pos hC
  have hb := mul_le_mul_of_nonneg_left (h.sep _ hp) (div_pos hD (sq_pos_of_pos hC)).le
  have hu := mul_le_of_le_one_right
    (show 0 ≤ 2*(C^2*(2*spreadCost C*(σ*(b-a)))) by positivity) (arcWeight_le (stateZ p))
  apply le_of_mul_le_mul_right _ hD
  rw [show 1/C^3*(b-a) = (b-a)/C^2*(1/C) by field_simp]
  linarith only [hh,ho,hb,hu]

end MiddleBox
end PeriodicFronts

