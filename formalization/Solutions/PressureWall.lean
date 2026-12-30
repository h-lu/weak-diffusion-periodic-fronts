module
public import Solutions.StatePosition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Curvature test for the inverse-slope barrier

Write D = l² - y². At contact multiply the inequality for D(v-r)
by the positive pressure p. The resulting function D - (C+rD)p
avoids differentiating a quotient twice.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η l y C r : ℝ} {Y : ℝ → X d} {n : ST}

theorem weight_half : (∫ y in levels, (1-y)) = 1/2 := by
  rw [levels,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const,integral_id]
  norm_num

theorem FullProfile.centre_min (h : FullProfile ε Y n) (t : ℝ) :
    Plan.slope (quantile d n) t 0 ≤ shift (quantile d n) t := by
  have hu : IntegrableOn (fun y : ℝ => 1-y) levels :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self
  let v := Plan.slope (quantile d n) t
  have h₁ := setIntegral_mono_on (hu.mul_const (v 0))
    (h.weighted_slope_integral t zero_level).1 measurableSet_Ico
    (fun y hy => mul_le_mul_of_nonneg_left (h.slope_mono t zero_level hy hy.1)
      (sub_nonneg.mpr hy.2.le))
  rw [integral_mul_const,weight_half] at h₁
  rw [h.shift_integral]
  change v 0 ≤ _
  linarith only [h₁]

theorem FullProfile.shift_pos (h : FullProfile ε Y n) (t : ℝ) :
    0 < shift (quantile d n) t :=
  (h.slope_pos _ (levels_open zero_level)).trans_le (h.centre_min t)

theorem FullProfile.centre_pressure (h : FullProfile ε Y n) (t : ℝ) :
    1 ≤ shift (quantile d n) t * inverseSlope (quantile d n) t 0 := by
  rw [inverseSlope,← mul_div_assoc,mul_one,le_div_iff₀ (h.slope_pos _ (levels_open zero_level)),one_mul]
  exact h.centre_min t

private theorem wall_algebra {P p v u : ℝ} (hp : 0 < p) (hr : 0 < r) (hP : 1 ≤ r*P)
    (hu : 4*r < u) (hy : y^2 ≤ 1) (h₁ : -2*y - (-2*r*y*p + u*v) = 0)
    (h₂ : -2 + 2*r*p + 4*r*y*v - u*(-2*P) ≤ 0) : False := by
  have hu' : 0 < u := by linarith
  have hP' : 0 < P := pos_of_mul_pos_right (by linarith : 0 < r*P) hr.le
  have hb : 4 < u*P := by linarith only [hP,mul_lt_mul_of_pos_right hu hP']
  have hv : -2 ≤ u*y*v := by
    linarith only [hy,congrArg (y * ·) h₁,show 0 ≤ r*y^2*p by positivity]
  linarith only [hu,hr,mul_lt_mul_of_pos_left hb hu',
    mul_le_mul_of_nonneg_left hv hr.le,mul_le_mul_of_nonneg_left h₂ hu'.le,
    show 0 ≤ u*r*p by positivity]

def pressureWall (l C r : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  (l^2-y^2) - (C + r*(l^2-y^2))*p y

theorem pressure_contact {p : ℝ → ℝ} {P : ℝ} (hp : 0 < p y)
    (hd : ContDiffAt ℝ ∞ p y) (hr : 0 < r) (hP : 1 ≤ r*P)
    (hC : 4*r < C) (hl : y^2 < l^2) (hy : y^2 ≤ 1)
    (hm : IsLocalMax (pressureWall l C r p) y) :
    deriv (deriv p) y ≠ -2*P := by
  let D := fun z : ℝ => l^2-z^2
  let U := fun z => C + r*D z
  let g := fun z => -2*z - (-2*r*z*p z + U z * deriv p z)
  have hD (z : ℝ) : HasDerivAt D (-2*z) z :=
    (((hasDerivAt_id' z).fun_pow 2).const_sub (l^2)).congr_deriv (by ring)
  have hU (z : ℝ) : HasDerivAt U (-2*r*z) z :=
    (((hD z).const_mul r).const_add C).congr_deriv (by ring)
  have he : ∀ᶠ z in 𝓝 y, HasDerivAt (pressureWall l C r p) (g z) z := by
    have h₀ : ContDiffAt ℝ 1 p y := hd.of_le (by simp)
    filter_upwards [h₀.eventually (by simp)] with z hz
    exact (hD z).fun_sub ((hU z).fun_mul (hz.differentiableAt (by simp)).hasDerivAt)
  have hv := (hd.differentiableAt (by simp)).hasDerivAt
  have hw := ((smooth_derivAt hd).differentiableAt (by simp)).hasDerivAt
  have hg : HasDerivAt g (-2+2*r*p y+4*r*y*deriv p y-U y*deriv (deriv p) y) y := by
    have h₀ := hasDerivAt_id' y
    refine ((h₀.const_mul (-2)).fun_sub (((h₀.const_mul (-2*r)).fun_mul hv).fun_add
      ((hU y).fun_mul hw))).congr_deriv ?_
    ring
  obtain ⟨h₁,h₂⟩ := spatial_max_sign hm he hg
  intro h
  rw [h] at h₂
  exact wall_algebra hp hr hP (hC.trans_le (le_add_of_nonneg_right
    (mul_nonneg hr.le (sub_nonneg.mpr hl.le)))) hy h₁ h₂

end PeriodicFronts
