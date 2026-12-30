module
public import Solutions.SweepBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variation on either side of the unique minimum of the cubic speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Sweep
open Radial TrialFlow Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Cubic
variable {F H : ℝ → ℝ}


def early (w F : ℝ → ℝ) := ∫ t in (0:ℝ)..1, F (level t) * nMinus w t
def late (w F : ℝ → ℝ) := ∫ t in (0:ℝ)..1, F (level t) * nPlus w t

variable (hw : Speed w)
include hw

theorem early_int (hc : ContinuousOn F band) :
    IntervalIntegrable (fun t => F (level t) * nMinus w t) volume 0 1 :=
  on_segment ((minus_int hw).continuousOn_mul (Reset.compose_level hc) isCompact_Icc)
    le_rfl le_rfl zero_le_one

theorem late_int (hc : ContinuousOn F band) :
    IntervalIntegrable (fun t => F (level t) * nPlus w t) volume 0 1 :=
  on_segment ((plus_int hw).continuousOn_mul (Reset.compose_level hc) isCompact_Icc)
    le_rfl le_rfl zero_le_one

theorem split (hc : ContinuousOn F band) :
    form w F = Cubic.W w 0 * F sLow - Cubic.W w 1 * F sHigh +
      (late w F - early w F) := by
  rw [form_band hw,late,early,← intervalIntegral.integral_sub (late_int hw hc) (early_int hw hc)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [split_deriv,mul_sub]

omit hw in
theorem early_pos (h : ∀ s ∈ band, 0 ≤ F s) (w : ℝ → ℝ) : 0 ≤ early w F :=
  intervalIntegral.integral_nonneg zero_le_one
    fun _ ht => mul_nonneg (h _ (level_mem ht)) (nMinus_nonneg _ _)

omit hw in
theorem late_pos (h : ∀ s ∈ band, 0 ≤ F s) (w : ℝ → ℝ) : 0 ≤ late w F :=
  intervalIntegral.integral_nonneg zero_le_one
    fun _ ht => mul_nonneg (h _ (level_mem ht)) (nPlus_nonneg _ _)

theorem early_upper (hc : ContinuousOn F band) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, F (level t) ≤ C) :
    early w F ≤ C*(105/1000) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_bounds hw).1 hC)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (early_int hw hc)
    ((on_segment (minus_int hw) le_rfl le_rfl zero_le_one).const_mul _)
    (fun _ ht => mul_le_mul_of_nonneg_right (h _ ht) (nMinus_nonneg _ _))

theorem late_upper (hc : ContinuousOn F band) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, F (level t) ≤ C*(1-t)) :
    late w F ≤ C*(23/1000) := by
  obtain ⟨c,hc'⟩ := exists_cut hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc'.moment_plus hC)
  rw [← intervalIntegral.integral_const_mul]
  have hi := on_segment ((plus_int hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) from
      continuousOn_const.sub (continuousOn_id' _)) isCompact_Icc)
    le_rfl le_rfl zero_le_one
  refine intervalIntegral.integral_mono_on zero_le_one (late_int hw hc)
    (hi.const_mul _) (fun t ht => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ ht) (nPlus_nonneg _ _)

end Sweep

end PeriodicFronts
