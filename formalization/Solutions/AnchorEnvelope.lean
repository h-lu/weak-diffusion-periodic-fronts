module
public import Solutions.AnchorSigned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint affine estimates for the signed coefficient and its variation cost
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def longRate (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  (163755/1000000 * ShiftMode.envelope f w v + 8/100 * share f w v) / weight f w v

def shortRate (f : Shape) (w : ℝ → ℝ) (v : ℝ) :=
  ShiftMode.brief f w v / weight f w v

variable (hf : f.Valid d) (hw : Speed w) (hv : 0 < v)
include hf hw hv

theorem long_rate_le :
    longRate f w v ≤ 291/1000 - 108/1000 * coefficient f w v := by
  have ha := share_bounds hf hw hv
  have hb := weight_lower hf hw hv
  have hm := mul_le_mul_of_nonneg_right (Cubic.W_ends hw).1.1.le
    (show 0 ≤ 1-share f w v by linarith only [ha.2])
  rw [longRate,coefficient,div_le_iff₀ (weight_pos hf hw hv),sub_mul,
    mul_assoc,sub_mul,div_mul_cancel₀ _ (weight_pos hf hw hv).ne',ShiftMode.envelope]
  rcases le_total (share f w v) (1-share f w v) with h|h
  · rw [max_eq_left h]
    linarith only [ha.1,hb,hm]
  rw [max_eq_right h]
  linarith only [ha.2,hb,hm]

theorem short_rate_le :
    shortRate f w v ≤ 246/1000 + 23/100 * coefficient f w v := by
  have ha := share_bounds hf hw hv
  have hb := weight_lower hf hw hv
  have hm := mul_le_mul_of_nonneg_right (Cubic.W_ends hw).1.2.le
    (show 0 ≤ 1-share f w v by linarith only [ha.2])
  rw [shortRate,coefficient,div_le_iff₀ (weight_pos hf hw hv),add_mul,
    mul_assoc,sub_mul,div_mul_cancel₀ _ (weight_pos hf hw hv).ne',
    ShiftMode.brief,ShiftMode.envelope]
  rcases le_total (share f w v) (1-share f w v) with h|h
  · rw [max_eq_left h]
    linarith only [ha.1,hb,hm]
  rw [max_eq_right h]
  linarith only [ha.2,hb,hm]

theorem long_cap : longRate f w v ≤ 312/1000 := by
  rw [longRate,div_le_iff₀ (weight_pos hf hw hv),ShiftMode.envelope]
  have ha := share_bounds hf hw hv
  have hb := weight_lower hf hw hv
  rcases le_total (share f w v) (1-share f w v) with h|h
  · rw [max_eq_left h]
    linarith only [ha.1,hb]
  rw [max_eq_right h]
  linarith only [ha.2,hb]

end AnchorError

end PeriodicFronts
