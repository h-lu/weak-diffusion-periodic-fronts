module
public import Solutions.LongQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Displacement above the centre for a long region
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Region d f w) (hp : center d f w < TrialFlow.project d f w)
include h hp


theorem Region.tall_jump (hc : UpperPrice.criterion d f w (Ceiling.scaled d)
      (TrialFlow.project d f w) (lossAt d f w))
    (hs : 3/20*TrialFlow.project d f w*gap d ≤ 1-f.z sLow) :
    jump d f w ≤ 3*(TrialFlow.trial d f w).No := by
  have hq := project_pos h.valid h.speed
  have hv := (gamma_all (Ceiling.scaled_pos h.near.low) hq
    (UpperPrice.shift_pos h.near h.valid).le
    ((reciprocal h.near).trans (by linarith only [h.project_large]))).trans h.ceiling
  have hd : jump d f w ≤ 4 := h.jump_small hp hs
  have ht := h.tall_loss hp hs
  have hu : gap d*jump d f w^2 ≤ 1/3*lossAt d f w := by
    have hb : 0 ≤ jump d f w := abs_nonneg _
    linarith only [ht,mul_le_mul_of_nonneg_left hd (mul_nonneg h.near.1.le hb)]
  exact h.upper_test hp hc (h.center_width hp) hv ht hu (by norm_num : (0:ℝ) ≤ 11/5)
    (by norm_num) (by norm_num)

theorem Region.short_jump (hc : UpperPrice.criterion d f w (Ceiling.scaled d)
      (TrialFlow.project d f w) (lossAt d f w))
    (hs : 1-f.z sLow ≤ 3/20*TrialFlow.project d f w*gap d)
    (hl : gap d ≤ 3*(1-f.z sLow)) :
    jump d f w ≤ 3*(TrialFlow.trial d f w).No := by
  have hv := gamma_short (Ceiling.scaled_pos h.near.low) h.ceiling (reciprocal h.near)
    h.project_large (UpperPrice.shift_pos h.near h.valid).le (h.small_shift hs)
  have ht : gap d*jump d f w ≤ 1*lossAt d f w := by rw [one_mul]; exact h.loss hp
  have hd : jump d f w ^ 2 ≤ 3/4*TrialFlow.project d f w := h.jump_square hp hl
  have hu : gap d*jump d f w^2 ≤ 11/10*lossAt d f w := by
    linarith only [h.short_loss hp hs,mul_le_mul_of_nonneg_left hd h.near.1.le,h.loss_pos hp]
  exact h.upper_test hp hc hs hv ht hu (by norm_num : (0:ℝ) ≤ 17/10)
    (by norm_num) (by norm_num)

theorem Region.upper_jump (hb : ∀ y ∈ levels, 1/Ceiling.scaled d ≤ press f w y)
    (hl : gap d ≤ 3*(1-f.z sLow)) :
    jump d f w ≤ 3*(TrialFlow.trial d f w).No := by
  have hh := CutCost.project_above h.valid h.speed hp
    (right_mem_Icc.mpr (h.valid.level low_band).1)
  have hc := UpperPrice.criterion_of_loss h.near h.valid h.speed h.regular
    (project_pos h.valid h.speed) le_rfl hh (Ceiling.scaled_pos h.near.low)
    hb (h.loss_pos hp).le le_rfl
  exact (le_total _ _).elim (fun he => h.tall_jump hp hc he) (fun he => h.short_jump hp hc he hl)

end LongRange

end PeriodicFronts
