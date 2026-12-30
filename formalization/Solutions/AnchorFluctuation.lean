module
public import Solutions.AnchorEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the anchored response in terms of derivative energy alone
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hv : 0 < v) (hu : Smooth U)
include hf hw hv hu

theorem short_error :
    |fluctuation f w U v| ≤ shortRate f w v * (size U (f.z sLow) * √(TraceCost.span f)) := by
  have hm := ShiftMode.envelope_pos hf hw hv
  have hs := (share_bounds hf hw hv).1
  have ht : 0 ≤ size U (f.z sLow) := sqrt_nonneg _
  let C := size U (f.z sLow)*√(TraceCost.span f)
  have hc : 0 ≤ C := mul_nonneg ht (sqrt_nonneg _)
  rw [fluctuation,abs_div,abs_of_pos (weight_pos hf hw hv),shortRate,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (weight_pos hf hw hv).le
  refine le_trans (ShiftMode.speed_moments (a := ShiftMode.envelope f w v*C) (b := 0)
    (l := share f w v*C) (r := 0) hw (remainder_cont hf hv hu w)
      (by positivity) le_rfl (by positivity) le_rfl ?_ ?_) ?_
  · intro t hx
    have hi := Cubic.level_mem (Ioo_subset_Icc_self hx)
    rw [remainder,abs_mul,zero_mul,add_zero]
    exact mul_le_mul (ShiftMode.centered_bound hf hv w hi) (gap_short hf hu hi)
      (abs_nonneg _) hm
  · intro t hx hl
    have hi := Ioo_subset_Icc_self hx
    rw [remainder,abs_mul,zero_mul,add_zero]
    exact mul_le_mul (ShiftMode.centered_late hf hw hv hi hl)
      (gap_short hf hu (Cubic.level_mem hi)) (abs_nonneg _) hs
  rw [ShiftMode.brief]
  dsimp only [C]
  exact le_of_eq (by ring)

include hn

theorem long_error :
    |fluctuation f w U v| ≤ longRate f w v * size U (f.z sLow) := by
  have hm := ShiftMode.envelope_pos hf hw hv
  have hs := (share_bounds hf hw hv).1
  let C := size U (f.z sLow)
  have ht : 0 ≤ C := sqrt_nonneg _
  rw [fluctuation,abs_div,abs_of_pos (weight_pos hf hw hv),longRate,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (weight_pos hf hw hv).le
  refine le_trans (ShiftMode.speed_moments (a := ShiftMode.envelope f w v*C*(78/100))
    (b := ShiftMode.envelope f w v*C*(321/1000)) (l := share f w v*C*(1/6))
    (r := share f w v*C*(1745/1000)) hw (remainder_cont hf hv hu w)
      (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_) ?_
  · intro t hx
    have hi := Cubic.level_mem (Ioo_subset_Icc_self hx)
    rw [remainder,abs_mul]
    refine (mul_le_mul (ShiftMode.centered_bound hf hv w hi) (gap_early hn hf hu hx)
      (abs_nonneg _) hm).trans ?_
    dsimp only [C,ShiftMode.envelope]
    exact le_of_eq (by ring)
  · intro t hx hl
    have hi := Ioo_subset_Icc_self hx
    rw [remainder,abs_mul]
    refine (mul_le_mul (ShiftMode.centered_late hf hw hv hi hl) (gap_late hn hf hu hi hl)
      (abs_nonneg _) hs).trans ?_
    dsimp only [C]
    exact le_of_eq (by ring)
  change _ ≤ _ * C
  linarith only [mul_nonneg hs ht]

end AnchorError

end PeriodicFronts
