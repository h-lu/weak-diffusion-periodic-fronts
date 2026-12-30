module
public import Solutions.ShiftHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A signed speed estimate with distinct weights for the early and late errors
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Stationary TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable {F : ℝ → ℝ}

theorem speed_moments (hw : Speed w) (hc : ContinuousOn F band)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, |F (Cubic.level t)| ≤ a+b*Reset.extent t)
    (ht : ∀ t ∈ Ioo (0:ℝ) 1, 387/1000 ≤ t → |F (Cubic.level t)| ≤ l+r*(1-t)) :
    |late w F - early w F| ≤
      105/1000*a + 255/1000*b + (239/1000*l + 23/1000*r) := by
  obtain ⟨hi,hm⟩ := Reset.charge_int hw hb ha hl hr
  have hj := (late_int hw hc).sub (early_int hw hc)
  rw [late,Sweep.early,← intervalIntegral.integral_sub (late_int hw hc) (early_int hw hc),add_comm
    (105/1000*a)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hj.abs hi ?_) hm
  intro t hu
  have h₁ := mul_le_mul_of_nonneg_right (he t hu) (Cubic.nMinus_nonneg w t)
  have h₂ : |F (Cubic.level t)| * Cubic.nPlus w t ≤ (l+r*(1-t))*Cubic.nPlus w t := by
    rcases lt_or_ge t (387/1000) with hx|hx
    · rw [Cubic.plus_zero hw ⟨hu.1,hx⟩,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (ht t hu hx) (Cubic.nPlus_nonneg w t)
  dsimp only [Reset.charge]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Cubic.nMinus_nonneg w t),
    abs_of_nonneg (Cubic.nPlus_nonneg w t)]
  linarith only [h₁,h₂]

def envelope (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  max (1-share f w v) (share f w v)

def mismatch (f : Shape) (w U : ℝ → ℝ) (v s : ℝ) :=
  centeredProfile f w v s * interpolant f U s

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (h : Law (f.z sLow) U T)
include hf hv h

theorem mismatch_cont (w : ℝ → ℝ) :
    ContinuousOn (mismatch f w U v) band :=
  (cent_cont hf hv w).mul (interp_cont hf h)

omit h

theorem mismatch_early (w : ℝ → ℝ) (hs : s ∈ band) :
    |mismatch f w U v s| ≤ envelope f w v * |interpolant f U s| := by
  rw [mismatch,abs_mul]
  exact mul_le_mul_of_nonneg_right (centered_bound hf hv w hs) (abs_nonneg _)

include hw

theorem mismatch_late (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    |mismatch f w U v (Cubic.level t)| ≤ share f w v * |interpolant f U (Cubic.level t)| := by
  rw [mismatch,abs_mul]
  exact mul_le_mul_of_nonneg_right (centered_late hf hw hv ht hl) (abs_nonneg _)

end ShiftMode

end PeriodicFronts
