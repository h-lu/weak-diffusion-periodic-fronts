module
public import Solutions.DisplaceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Observation times compared with both endpoints of the normalized displacement
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Observation
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d)
include hf

theorem time_bounds (ht : t ∈ Icc (0:ℝ) 1) :
    B (f.z sLow) * disp f (Cubic.level t) ≤ t ∧
      t ≤ B (f.z (Cubic.level t)) * disp f (Cubic.level t) := by
  have hw : 0 < width := Cubic.width_pos
  have he : Cubic.level t - sLow = t * width := by
    change sLow + t*width - sLow = _
    ring
  rw [disp,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hw,le_div_iff₀ hw,← he]
  exact hf.shift_bounds low_band (Cubic.level_mem ht)

theorem time_complement (ht : t ∈ Icc (0:ℝ) 1) :
    1-t ≤ Sweep.reach f - disp f (Cubic.level t) := by
  have he := (hf.shift_bounds (Cubic.level_mem ht) high_band).2
  have hi := (disp_inc hf).monotoneOn (Cubic.level_mem ht) high_band (Cubic.level_mem ht).2
  have hw : 0 < width := Cubic.width_pos
  have hu : sHigh - Cubic.level t = (1-t)*width := by
    unfold Cubic.level width Cubic.width
    ring
  apply le_trans (b := B (f.z sHigh) * (disp f sHigh - disp f (Cubic.level t)))
  · rw [disp,disp,← sub_div,sub_sub_sub_cancel_right,← mul_div_assoc,le_div_iff₀ hw,← hu]
    exact he
  exact mul_le_of_le_one_left (sub_nonneg.mpr hi) (B_le_one _)

theorem crossing_scale (ht : t ∈ Icc (0:ℝ) 1) :
    t * Reset.Z f t ≤ scaledMass d * B (Reset.Z f t) := by
  have hv := Reset.Z_mem hf ht
  have he := mul_le_mul_of_nonneg_right (time_bounds hf ht).2 hv.1
  have hi := mul_le_mul_of_nonneg_left (crossing_upper hf (Cubic.level_mem ht))
    (B_pos (levels_open hv)).le
  unfold Reset.Z at he hi ⊢
  linarith only [he,hi]

theorem frac_bounds (ht : t ∈ Icc (0:ℝ) 1) :
    t ≤ Sweep.frac f (Cubic.level t) ∧
      Sweep.frac f (Cubic.level t) ≤ 1 - (1-t)/Sweep.reach f := by
  refine ⟨Sweep.spread hf ht,?_⟩
  rw [Sweep.frac,le_sub_iff_add_le,← add_div,div_le_one (Sweep.reach_pos hf)]
  linarith only [time_complement hf ht]

end Observation

end PeriodicFronts
