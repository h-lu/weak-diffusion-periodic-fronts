module
public import Solutions.ObservedRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrated pressure difference from the high observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open Stationary Green TrialFlow TraceCost AnchorError
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def radius (f : Shape) := √(radiusSq (f.z sLow) (f.z sHigh))

theorem high_mem (hf : f.Valid d) : f.z sHigh ∈ Icc 0 (f.z sLow) :=
  ⟨(hf.level high_band).1,hf.z_anti low_band high_band band_order.le⟩

theorem radius_nonneg (f : Shape) : 0 ≤ radius f := sqrt_nonneg _

theorem radius_sq (hf : f.Valid d) : radius f ^ 2 = radiusSq (f.z sLow) (f.z sHigh) :=
  sq_sqrt ((variance_nn (hf.level low_band) (high_mem hf)).trans
    (variance_le (hf.level low_band) (high_mem hf)))

theorem radius_le (hn : Near d) (hf : f.Valid d) : radius f ≤ 646/1000 * f.z sLow := by
  have hz := hf.level low_band
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hz.1)
  rw [radius_sq hf]
  linarith only [radius_bound hz (high_mem hf) (high_le hn hf),sq_nonneg (f.z sLow)]

theorem absolute (hf : f.Valid d) (hr : Regular f w) :
    (∫ x in Ico 0 (f.z sLow), |press f w x - press f w (f.z sHigh)|) ≤
      radius f * gradSize f w := by
  have hz := hf.level low_band
  have hb := high_mem hf
  have he := deviation_le (regularity hr) hz hb
  rw [deviation,intervalIntegral.integral_of_le hz.1,← integral_Ico_eq_integral_Ioc] at he
  refine le_trans (le_of_eq ?_) (he.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (variance_le hz hb)) (grad_nonneg f w)))
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  dsimp only
  rw [field_eq _ _ (short hz hx),field_eq _ _ (hf.level high_band),dev,dev,sub_sub_sub_cancel_right]

theorem averaged (hf : f.Valid d) (hr : Regular f w) :
    |(∫ x in Ico 0 (f.z sLow), dev f w x) - f.z sLow*ShiftMode.high f w| ≤
      radius f * gradSize f w := by
  have hz := hf.level low_band
  have hs : Ico (0:ℝ) (f.z sLow) ⊆ levels := fun _ hx => short hz hx
  have hi : IntegrableOn (dev f w) (Ico 0 (f.z sLow)) :=
    ((((regularity hr).cont.mono (shorter hz)).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ico_subset_Icc_self).congr_fun
      (fun x hx => field_eq f w (hs hx)) measurableSet_Ico
  have hj : IntegrableOn (fun _ => ShiftMode.high f w) (Ico 0 (f.z sLow)) :=
    integrableOn_const measure_Ico_lt_top.ne
  have ht : (∫ x in Ico 0 (f.z sLow), ShiftMode.high f w) =
      f.z sLow*ShiftMode.high f w := by
    rw [setIntegral_const,Real.volume_real_Ico_of_le hz.1,sub_zero,smul_eq_mul]
  rw [← ht,← integral_sub hi hj]
  refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) (absolute hf hr))
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  change |(press f w x - press f w (f.z sLow)) -
    (press f w (f.z sHigh) - press f w (f.z sLow))| = _
  rw [sub_sub_sub_cancel_right]

end ObservedMean

end PeriodicFronts
