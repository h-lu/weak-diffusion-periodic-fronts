module
public import Checks.Conventions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The heat kernel in the physical variables, §2.1

Spatial L¹ estimates, the primitive of the divergence kernel on a half-line,
and the time integral of its singular norm. The diffusion coefficient is
kept inside the physical kernel throughout.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
variable {ε t : ℝ}

theorem heat_pos (hε : 0 < ε) (ht : 0 < t) (z : ℝ) : 0 < kernel ε t z := by
  unfold kernel
  positivity

theorem heat_sym (ε t z : ℝ) : kernel ε t (-z) = kernel ε t z := by
  simp only [kernel, neg_sq]

theorem heat_upper (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    |kernel ε t z| ≤ 1 / √(4*π*ε*t) := by
  rw [abs_of_pos (heat_pos hε ht z)]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    (by positivity)

theorem heat_cont (ε t : ℝ) : Continuous (kernel ε t) := by
  unfold kernel
  fun_prop

theorem heatX_cont (ε t : ℝ) : Continuous (kernelX ε t) := by
  unfold kernelX
  exact (continuous_id'.div_const _).neg.mul (heat_cont _ _)

theorem heat_limit {α : Type*} {l : Filter α} {a z : α → ℝ} {x : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (ha : Tendsto a l (𝓝 t)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => kernel ε (a i) (z i)) l (𝓝 (kernel ε t x)) := by
  unfold kernel
  have hd := (ha.const_mul (4*π*ε)).sqrt
  have hb := ((hz.pow 2).neg.div (ha.const_mul (4*ε)) (by positivity))
  simpa only [Pi.div_def, Function.comp_def] using
    (Real.continuous_exp.continuousAt.tendsto.comp hb).div hd (by positivity)

theorem heatX_limit {α : Type*} {l : Filter α} {a z : α → ℝ} {x : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (ha : Tendsto a l (𝓝 t)) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => kernelX ε (a i) (z i)) l (𝓝 (kernelX ε t x)) := by
  unfold kernelX
  simpa only [Pi.div_def] using
    (hz.div (ha.const_mul (2*ε)) (by positivity)).neg.mul (heat_limit hε ht ha hz)

private theorem heat_gauss (ε t : ℝ) : kernel ε t =
    fun z => exp (-(1 / (4*ε*t)) * z^2) / √(4*π*ε*t) := by
  funext z
  rw [kernel, show -(z^2) / (4*ε*t) = -(1 / (4*ε*t)) * z^2 by ring]

theorem heat_int (hε : 0 < ε) (ht : 0 < t) : Integrable (kernel ε t) := by
  rw [heat_gauss]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

theorem heat_mass (hε : 0 < ε) (ht : 0 < t) : (∫ z, kernel ε t z) = 1 := by
  rw [heat_gauss, integral_div, integral_gaussian,
    show π / (1 / (4*ε*t)) = 4*π*ε*t by rw [div_div_eq_mul_div]; ring]
  exact div_self (by positivity)

theorem heat_norm (hε : 0 < ε) (ht : 0 < t) : (∫ z, |kernel ε t z|) = 1 := by
  simp_rw [abs_of_pos (heat_pos hε ht _)]
  exact heat_mass hε ht

theorem heat_atTop (hε : 0 < ε) (ht : 0 < t) : Tendsto (kernel ε t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
    (by exact neg_lt_zero.mpr (by positivity) : -(1/(4*ε*t)) < 0))
  rw [heat_gauss]
  simpa [Function.comp_def] using h.div_const (√(4*π*ε*t))

theorem heat_atBot (hε : 0 < ε) (ht : 0 < t) : Tendsto (kernel ε t) atBot (𝓝 0) := by
  exact ((heat_atTop hε ht).comp tendsto_neg_atBot_atTop).congr (heat_sym ε t)

theorem heat_moment_int (hε : 0 < ε) (ht : 0 < t) :
    Integrable (fun z => z * kernel ε t z) := by
  rw [heat_gauss]
  simp_rw [← mul_div_assoc]
  exact (integrable_mul_exp_neg_mul_sq (by positivity)).div_const _

theorem heatX_int (hε : 0 < ε) (ht : 0 < t) : Integrable (kernelX ε t) := by
  refine ((heat_moment_int hε ht).div_const (2*ε*t)).neg.congr ?_
  refine Eventually.of_forall fun z => ?_
  simp only [kernelX, Pi.neg_apply]
  ring

theorem heatX_half (hε : 0 < ε) (ht : 0 < t) (b : ℝ) :
    (∫ z in Iic b, kernelX ε t z) = kernel ε t b := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => gaussian_slope ε t z)
    (heatX_int hε ht).integrableOn (heat_atBot hε ht), sub_zero]

theorem heatX_tail (hε : 0 < ε) (ht : 0 < t) (b : ℝ) :
    (∫ z in Ioi b, kernelX ε t z) = -kernel ε t b := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => gaussian_slope ε t z)
    (heatX_int hε ht).integrableOn (heat_atTop hε ht), zero_sub]

theorem heatX_mass (hε : 0 < ε) (ht : 0 < t) : (∫ z, kernelX ε t z) = 0 := by
  rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (heatX_int hε ht),
    compl_Iic, heatX_half hε ht, heatX_tail hε ht, add_neg_cancel]

/-- Prefactor in the L¹ norm of the derivative. -/
def heatCost (ε : ℝ) : ℝ := 2 / √(4*π*ε)

theorem heatCost_pos (hε : 0 < ε) : 0 < heatCost ε := by
  unfold heatCost
  positivity

theorem heatX_norm (hε : 0 < ε) (ht : 0 < t) :
    (∫ z, |kernelX ε t z|) = heatCost ε / √t := by
  have hl : (∫ z in Iic (0 : ℝ), |kernelX ε t z|) = ∫ z in Iic (0 : ℝ), kernelX ε t z := by
    refine setIntegral_congr_fun measurableSet_Iic fun z hz => abs_of_nonneg ?_
    exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hz (by positivity)))
      (heat_pos hε ht _).le
  have hr : (∫ z in Ioi (0 : ℝ), |kernelX ε t z|) = -(∫ z in Ioi (0 : ℝ), kernelX ε t z) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => abs_of_nonpos ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (div_nonneg (le_of_lt hz) (by positivity))) (heat_pos hε ht _).le
  rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (heatX_int hε ht).abs,
    compl_Iic, hl, hr, heatX_half hε ht, heatX_tail hε ht, neg_neg]
  simp only [kernel, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, exp_zero, heatCost,
    sqrt_mul (show 0 ≤ 4*π*ε by positivity) t]
  ring

theorem heat_first_moment (hε : 0 < ε) (ht : 0 < t) :
    (∫ z, |z| * kernel ε t z) = 2*ε*heatCost ε * √t := by
  have he : ∀ z, |z| * kernel ε t z = 2*ε*t * |kernelX ε t z| := by
    intro z
    rw [kernelX, abs_mul, abs_neg, abs_div, abs_of_pos (heat_pos hε ht _),
      abs_of_pos (by positivity : 0 < 2*ε*t)]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, heatX_norm hε ht]
  field_simp
  rw [Real.sq_sqrt ht.le, mul_comm]

/-- The singularity at the final time is integrable. -/
theorem singular_int {a t : ℝ} (h : a ≤ t) :
    IntegrableOn (fun r => 1 / √(t-r)) (Ioo a t) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := t-a) (b := 0)
    (by norm_num : (-1 : ℝ) < -(1/2))
  have hs := hi.comp_sub_left t
  rw [sub_sub_cancel, sub_zero, intervalIntegrable_iff_integrableOn_Ioo_of_le h] at hs
  refine hs.congr_fun ?_ measurableSet_Ioo
  intro r hr
  dsimp only
  rw [rpow_neg (sub_nonneg.mpr hr.2.le), sqrt_eq_rpow, one_div (_ ^ (_ : ℝ))]

theorem singular_integral {a t : ℝ} (h : a ≤ t) :
    (∫ r in Ioo a t, 1 / √(t-r)) = 2 * √(t-a) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_left (fun u => 1 / √u), sub_self]
  have he : EqOn (fun u : ℝ => 1 / √u) (fun u => u ^ (-(1/2) : ℝ)) (uIcc 0 (t-a)) := by
    rw [uIcc_of_le (sub_nonneg.mpr h)]
    intro x hx
    dsimp only
    rw [rpow_neg hx.1, sqrt_eq_rpow, one_div]
  rw [intervalIntegral.integral_congr he, integral_rpow (Or.inl (by norm_num)),
    show -(1/2 : ℝ) + 1 = 1/2 by norm_num, zero_rpow (by norm_num), ← sqrt_eq_rpow]
  ring

theorem singular_scaled {a t : ℝ} (h : a ≤ t) (C : ℝ) :
    IntegrableOn (fun r => C / √(t-r)) (Ioo a t) ∧
      (∫ r in Ioo a t, C / √(t-r)) = C * (2 * √(t-a)) := by
  simp_rw [show ∀ r : ℝ, C / √(t-r) = C * (1 / √(t-r)) by intro r; ring]
  rw [integral_const_mul, singular_integral h]
  exact ⟨(singular_int h).const_mul C, rfl⟩

/-- Uniform pointwise bound, sufficient on every compact interval of positive lags. -/
def slopeCap (ε t : ℝ) := (1 + 4*ε*t) / (2*ε*t*√(4*π*ε*t))

theorem slopeCap_cont (hε : 0 < ε) (ht : 0 < t) : ContinuousAt (slopeCap ε) t := by
  unfold slopeCap
  fun_prop (disch := positivity)

theorem heatX_upper (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    |kernelX ε t z| ≤ slopeCap ε t := by
  have hv : 0 < 4*ε*t := by positivity
  have hs : |z| ≤ 1 + z^2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have he := add_one_le_exp (z^2/(4*ε*t))
  have hb : |z| ≤ (1+4*ε*t) * exp (z^2/(4*ε*t)) := by
    have hu : 1 + z^2 ≤ (1+4*ε*t)*(z^2/(4*ε*t)+1) := by
      have hn : 0 ≤ z^2/(4*ε*t) := by positivity
      have heq : 4*ε*t*(z^2/(4*ε*t)) = z^2 := by field_simp
      linarith
    exact hs.trans (hu.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [kernelX, abs_mul, abs_neg, abs_div, abs_of_pos (heat_pos hε ht z),
    abs_of_pos (by positivity : 0 < 2*ε*t), kernel, neg_div, exp_neg, slopeCap]
  field_simp
  rw [show ε*t*4 = 4*ε*t by ring]
  linarith only [hb]

end PeriodicFronts
