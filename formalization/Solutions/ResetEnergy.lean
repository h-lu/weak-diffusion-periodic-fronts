module
public import Solutions.ResetAtoms
public import Solutions.GreenHardy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial energy, the anchored Hardy estimate and control of subintervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Green
variable {g u v : ℝ → ℝ} {C : ℝ}

def diss (v u : ℝ → ℝ) (x : ℝ) := v x * B x * deriv u x ^ 2
def energy (v u : ℝ → ℝ) := ∫ x in levels, diss v u x

namespace Law
variable (h : Law d f w v)
include h

theorem diss_nonneg (u : ℝ → ℝ) (hx : x ∈ levels) : 0 ≤ diss v u x :=
  mul_nonneg (mul_nonneg (h.pos hx).le (B_pos (levels_open hx)).le) (sq_nonneg _)

theorem energy_nonneg (u : ℝ → ℝ) : 0 ≤ energy v u :=
  setIntegral_nonneg measurableSet_Ico (fun _ hx => h.diss_nonneg u hx)

theorem diss_cont (hu : Smooth u) : ContinuousOn (diss v u) levels :=
  (h.cont.mul B_cont.continuousOn).mul (hu.diff.cont.pow _)

theorem diss_limits (u : ℝ → ℝ) (hx : x ∈ levels) :
    2/5 * square (endSlope u) x ≤ diss v u x ∧
      diss v u x ≤ 2*cap f * square (endSlope u) x := by
  have ht := sub_nonneg.mpr hx.2.le
  have hb := B_pos (levels_open hx)
  have hl := mul_le_mul (h.bounds hx).1 (B_lower hx) ht (h.pos hx).le
  have hu := mul_le_mul (h.bounds hx).2 (B_upper hx) hb.le (mul_nonneg h.cap_pos.le ht)
  unfold diss square endSlope
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (deriv u x))]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (deriv u x))]

theorem diss_int (hs : Slice u g C) : IntegrableOn (diss v u) levels := by
  refine (hs.endSlope_integrable.const_mul (2*cap f)).mono'
    ((h.diss_cont hs.regular).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [LevelTransition.ae_level] with x hx
  rw [Real.norm_of_nonneg (h.diss_nonneg u hx)]
  exact (h.diss_limits u hx).2

theorem energy_controls (hs : Slice u g C) (h₀ : u 0 = 0) :
    (∫ x in levels, square u x) ≤ 10 * energy v u := by
  have he := setIntegral_mono_on (hs.endSlope_integrable.const_mul (2/5:ℝ))
    (h.diss_int hs) measurableSet_Ico (fun _ hx => (h.diss_limits u hx).1)
  rw [integral_const_mul] at he
  have hh : (∫ x in levels, square u x) ≤ 4*∫ x in levels, square (endSlope u) x := hs.hardy h₀
  unfold energy
  linarith only [he,hh]

theorem energy_segment (hs : Slice u g C) (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    (∫ x in a..b, diss v u x) ≤ energy v u := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set (h.diss_int hs)
    (LevelTransition.ae_level.mono (fun _ hx => h.diss_nonneg u hx))
  exact (show Ioc a b ⊆ levels from
    fun _ hx => ⟨ha.1.trans hx.1.le,hx.2.trans_lt hb.2⟩).eventuallySubset

end Law

end Reset

end PeriodicFronts
