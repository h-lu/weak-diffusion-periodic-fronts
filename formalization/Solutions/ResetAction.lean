module
public import Solutions.ResetWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass and action of the two endpoint atoms and the signed derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {F G : ℝ → ℝ}

theorem act_congr (h : EqOn F G (Icc (0:ℝ) 1)) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :
    act f w y F = act f w y G := by
  rw [act,act,h (left_mem_Icc.mpr zero_le_one),h (right_mem_Icc.mpr zero_le_one)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc (fun _ ht => by rw [h ht])

theorem act_scale (f : Shape) (w : ℝ → ℝ) (y r : ℝ) (F : ℝ → ℝ) :
    act f w y (fun t => r*F t) = r * act f w y F := by
  unfold act
  rw [mul_add r,← integral_const_mul]
  simp only [mul_left_comm _ r]
  ring

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem act_integrable (hy : y ∈ levels) (hF : ContinuousOn F (Icc 0 1)) :
    IntegrableOn (fun t => coeff f w y t * F t) (Icc (0:ℝ) 1) :=
  (coeff_integrable hf hw hy).mul_continuousOn hF isCompact_Icc

theorem act_add (hy : y ∈ levels)
    (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) :
    act f w y (fun t => F t + G t) = act f w y F + act f w y G := by
  unfold act
  simp only [mul_add]
  rw [integral_add (act_integrable hf hw hy hF) (act_integrable hf hw hy hG)]
  ring

theorem act_sub (hy : y ∈ levels)
    (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) :
    act f w y (fun t => F t - G t) = act f w y F - act f w y G := by
  unfold act
  simp only [mul_sub]
  rw [integral_sub (act_integrable hf hw hy hF) (act_integrable hf hw hy hG)]
  ring

theorem coeff_total (hy : y ∈ levels) :
    (∫ t in Icc (0:ℝ) 1, coeff f w y t) =
      A f w y 1 * W w 1 - A f w y 0 * W w 0 + 1 := by
  obtain ⟨c,hc⟩ := exists_cut hw
  have hi := ((bulk_cont hf hy).intervalIntegrable_of_Icc (μ := volume) zero_le_one).neg.div_const
    (normal f w y)
  have h := hc.ibp le_rfl le_rfl zero_le_one (A_cont hf w hy) hi
    (fun t ht => ((drop_rate hf hy ht).sub_const _).div_const _)
  have hh : (∫ t in (0:ℝ)..1, -bulk f y t/normal f w y * W w t) = -1 := by
    simp only [div_mul_eq_mul_div,neg_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_neg,← normal_identity hf hw y]
    rw [neg_div,div_self (normal_pos hf hw hy).ne']
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact h.trans (by simp only [Pi.neg_apply]; rw [hh,sub_neg_eq_add])

theorem act_one (hy : y ∈ levels) : act f w y (fun _ => 1) = 1 := by
  simp only [act,mul_one,coeff_total hf hw hy,U,V]
  ring

theorem act_const (hy : y ∈ levels) (r : ℝ) : act f w y (fun _ => r) = r := by
  simpa only [mul_one,act_one hf hw hy] using act_scale f w y r (fun _ => 1)

omit hf in
theorem act_band (f : Shape) (y : ℝ) (F : ℝ → ℝ) :
    act f w y (fun t => F (level t)) =
      (w sLow * ((f.P sLow y - f.mean w y) * F sLow) -
       w sHigh * ((f.P sHigh y - f.mean w y) * F sHigh) +
       ∫ s in band, deriv w s * ((f.P s y - f.mean w y) * F s)) / normal f w y := by
  have he : (∫ t in Icc (0:ℝ) 1, coeff f w y t * F (level t)) =
      (∫ s in band, deriv w s * ((f.P s y - f.mean w y) * F s)) / normal f w y := by
    rw [normalize,← intervalIntegral.integral_div,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [coeff,A,(W_deriv hw ht).deriv]
    ring
  rw [act,he,U,V,A,A,W,W,level_zero,level_one]
  ring

end Reset

end PeriodicFronts
