module
public import Solutions.AnchorGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The deviation from the high observation uses only the derivative energy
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

theorem gradient_step (hu : Smooth U) (hz : z ∈ levels) (ha : 0 ≤ a) (hb : b ≤ z)
    (hab : a ≤ b) :
    (U b-U a)^2 ≤ size U z ^ 2 * (distance b-distance a) := by
  rw [size_sq U hz]
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  have hi := (Icc_subset_Icc ha hb).trans (shorter hz)
  have hp := sub_pos.mpr (Reset.distance_inc (hi (left_mem_Icc.mpr hlt.le))
    (hi (right_mem_Icc.mpr hlt.le)) hlt)
  apply le_of_mul_le_mul_right _ hp
  linarith only [gradient_test hu hz ha hb hlt.le (U b-U a) (distance b-distance a)]

def gapSignal (f : Shape) (U : ℝ → ℝ) (s : ℝ) := obs f U s - obs f U sHigh

theorem gap_high (f : Shape) (U : ℝ → ℝ) : gapSignal f U sHigh = 0 := sub_self _

variable (hn : Near d) (hf : f.Valid d) (hu : Smooth U)
include hf hu

theorem gap_cont : ContinuousOn (gapSignal f U) band :=
  (at_crossings hf (hu.cont.mono (shorter (hf.level low_band)))).sub continuousOn_const

theorem gap_square (hs : s ∈ band) :
    gapSignal f U s ^ 2 ≤ size U (f.z sLow) ^ 2 * (distance (f.z s) - distance (f.z sHigh)) :=
  gradient_step hu (hf.level low_band) (hf.level high_band).1
    (hf.z_anti low_band hs hs.1) (hf.z_anti hs high_band hs.2)

theorem gap_short (hs : s ∈ band) :
    |gapSignal f U s| ≤ size U (f.z sLow) * √(TraceCost.span f) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [sq_abs,mul_pow,sq_sqrt (span_nonneg hf)]
  exact (gap_square hf hu hs).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (Reset.distance_inc.monotoneOn (hf.level hs)
      (hf.level low_band) (hf.z_anti low_band hs hs.1)) le_rfl) (sq_nonneg _))

include hn

theorem gap_early (ht : t ∈ Ioo (0:ℝ) 1) :
    |gapSignal f U (Cubic.level t)| ≤ size U (f.z sLow) * (78/100+321/1000*Reset.extent t) := by
  have hm := (sub_le_self _ (Reset.distance_nonneg (hf.level high_band))).trans
    (Reset.Z_distance hf hn (Ioo_subset_Ioc_self ht))
  have he : 0 ≤ Reset.extent t :=
    (Reset.distance_nonneg (Reset.Z_mem hf (Ioo_subset_Icc_self ht))).trans
      (Reset.Z_distance hf hn (Ioo_subset_Ioc_self ht))
  have hi : Reset.extent t ≤ (78/100+321/1000*Reset.extent t)^2 := by
    linarith only [he,sq_nonneg (78/100-321/1000*Reset.extent t)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (by positivity))
  rw [sq_abs,mul_pow]
  exact (gap_square hf hu (Cubic.level_mem (Ioo_subset_Icc_self ht))).trans
    (mul_le_mul_of_nonneg_left (hm.trans hi) (sq_nonneg _))

theorem gap_late (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    |gapSignal f U (Cubic.level t)| ≤ size U (f.z sLow) * (1/6+1745/1000*(1-t)) := by
  apply root_line (C := size U (f.z sLow)) ht.2 (sqrt_nonneg _)
  rw [mul_comm _ (size U (f.z sLow)^2)]
  exact (gap_square hf hu (Cubic.level_mem ht)).trans
    (mul_le_mul_of_nonneg_left (Reset.Z_last_distance hf hn ht hl) (sq_nonneg _))

end AnchorError

end PeriodicFronts
