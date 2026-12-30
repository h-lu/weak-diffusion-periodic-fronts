module
public import Solutions.ResidualCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior pressure from the integrated speed after a level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem speed_tail (hy : y ∈ Ico 0 (f.z sLow)) :
    (f.z sLow-y)*low f y ≤ scaledMass d := by
  have hz := hf.level low_band
  have hi := low_short hf hz
  have hu : Ico y (f.z sLow) ⊆ Ico 0 (f.z sLow) := Ico_subset_Ico_left hy.1
  have he := setIntegral_mono_on
    (integrableOn_const (C := low f y) measure_Ico_lt_top.ne)
    (hi.mono_set hu) measurableSet_Ico (fun x hx =>
      UpperPrice.monotone_low hf (short hz hy) (short hz (hu hx)) hx.1)
  rw [setIntegral_const,volume_real_Ico,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr hy.2.le)] at he
  rw [← actual_inside hf]
  refine he.trans (setIntegral_mono_set hi ?_ hu.eventuallySubset)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact (div_pos (hf.vel_pos low_band (short hz hx)) Cubic.width_pos).le

include hw

theorem speed_gain (hy : y ∈ levels) :
    525/548*Sweep.ell f (low f y) ≤ press f w y*(B y*Sweep.reach f) := by
  have hp := press_pos hf hw hy
  have he := mean_velocity hf hw (levels_open hy) hp
  rw [recover_low hf hw hy] at he
  have h := Sweep.gain_lower hf hw
    (show 0 < low f y from div_pos (hf.vel_pos low_band hy) Cubic.width_pos)
  rwa [Sweep.gain,he,mul_assoc] at h

theorem mass_floor (hy : y ∈ Ico 0 (f.z sLow)) (ht : t ∈ Ico 0 1)
    (he : 2*t*scaledMass d ≤ (1-t)*Sweep.reach f*(f.z sLow-y)) :
    525/548*(2*(t+t^3/3+t^5/5)) ≤ press f w y*(B y*Sweep.reach f) := by
  have h := short (hf.level low_band) hy
  refine le_trans (mul_le_mul_of_nonneg_left (Cubic.log_lower
    (show 0 < low f y from div_pos (hf.vel_pos low_band h) Cubic.width_pos) ht
    (x := low f y+Sweep.reach f) ?_) (by norm_num : (0:ℝ) ≤ 525/548)) (speed_gain hf hw h)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hy.2)
  linarith only [he,mul_le_mul_of_nonneg_left (speed_tail hf hy) ht.1]

end Residual

end PeriodicFronts
