module
public import Solutions.InverseEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Whole-line mass identities in inverse coordinates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η y a : ℝ} {Y : ℝ → X d} {n : ST}

/-- Minus twice the mass to the left of the reflected inverse point. -/
def leftPrimitive (Y : ℝ → X d) (n : ST) (t y : ℝ) :=
  -2 * (sensor Y t / 4 + anchored (n t) (d - quantile d n t y))

namespace FullProfile

theorem left_deriv (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (leftPrimitive Y n t) ((1-y)*Plan.slope (quantile d n) t y) y := by
  have hd := ((h.quantile_space t hy).differentiableAt (by simp)).hasDerivAt
  have ha := anchored_deriv (h.space t).continuous
  have he : 2*n t (d+quantile d n t y)-1 = y := h.level_quantile t hy
  refine ((((ha _).comp y (hd.const_sub d)).const_add (sensor Y t / 4)).const_mul
    (-2)).congr_deriv ?_
  rw [h.symm]
  unfold Plan.slope
  linear_combination -deriv (quantile d n t) y * he

theorem left_limit (h : FullProfile ε Y n) (t : ℝ) :
    Tendsto (leftPrimitive Y n t) (𝓝[<] 1) (𝓝 0) := by
  have hh := (((h.anchor_left t).comp (centre_to_left (h.quantile_top t) d)).const_add
    (sensor Y t / 4)).const_mul (-2)
  rw [add_neg_cancel,mul_zero] at hh
  exact hh

theorem weighted_slope_integral (h : FullProfile ε Y n) (t : ℝ) (ha : a ∈ levels) :
    IntegrableOn (fun y => (1-y)*Plan.slope (quantile d n) t y) (Ico a 1) ∧
    (∫ y in Ico a 1, (1-y)*Plan.slope (quantile d n) t y) = -leftPrimitive Y n t a := by
  have hi : Ico a 1 ⊆ openLevels := (Ico_subset_Ico_left ha.1).trans levels_open
  exact integrate_level_deriv ha (fun y hy => h.left_deriv t (hi hy))
    (fun y hy => mul_nonneg (sub_nonneg.mpr hy.2.le) (h.slope_pos t (hi hy)).le) (h.left_limit t)

theorem quantile_integral (h : FullProfile ε Y n) (t : ℝ) :
    IntegrableOn (quantile d n t) levels ∧
    (∫ y in levels, quantile d n t y) = -leftPrimitive Y n t 0 := by
  let G (y : ℝ) := leftPrimitive Y n t y - (1-y)*quantile d n t y
  have hd (y : ℝ) (hy : y ∈ levels) : HasDerivAt G (quantile d n t y) y := by
    have hq := ((h.quantile_space t (levels_open hy)).differentiableAt (by simp)).hasDerivAt
    refine ((h.left_deriv t (levels_open hy)).fun_sub
      (((hasDerivAt_id' y).const_sub 1).fun_mul hq)).congr_deriv ?_
    unfold Plan.slope
    ring
  have hl : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_zero] using! (h.left_limit t).sub (h.quantile_boundary t)
  simpa only [G,h.quantile_zero,mul_zero,sub_zero,levels] using
    integrate_level_deriv zero_level hd (fun y hy => h.quantile_nn t hy) hl

theorem inverse_at (h : FullProfile ε Y n) (t : ℝ) :
    InverseAt (Y t) (quantile d n t) :=
  ⟨(h.quantile_integral t).1,n t,(h.space t).continuous,h.version t,h.inc t,
    fun _ hy => ⟨h.quantile_nn t hy,h.level_quantile t (levels_open hy)⟩⟩

theorem shift_integral (h : FullProfile ε Y n) (t : ℝ) :
    shift (quantile d n) t = 2 * (∫ y in levels, (1-y)*Plan.slope (quantile d n) t y) := by
  rw [shift,(h.quantile_integral t).2]
  exact congrArg (2 * ·) (h.weighted_slope_integral t zero_level).2.symm

theorem shift_eq (h : FullProfile ε Y n) :
    shift (quantile d n) = centredMass (base ∘ Y) n := by
  funext t
  rw [shift,(h.quantile_integral t).2,leftPrimitive,h.quantile_zero,sub_zero]
  simp only [sensor,centredMass,Function.comp_apply]
  ring

theorem reflected_anchor (h : FullProfile ε Y n) (t x : ℝ) :
    anchored (n t) (d+x) - anchored (n t) (d-x) = x := by
  let g (z : ℝ) := anchored (n t) (d+z) - anchored (n t) (d-z) - z
  have ha := anchored_deriv (h.space t).continuous
  have hg (z : ℝ) : HasDerivAt g 0 z := by
    refine ((((ha _).comp_const_add d z).fun_sub ((ha _).comp_const_sub d z)).fun_sub
      (hasDerivAt_id' z)).congr_deriv ?_
    rw [h.symm]
    ring
  have he := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) x 0
  simpa only [g,add_zero,sub_zero,sub_self,sub_eq_zero] using he

theorem anchor_floor (h : FullProfile ε Y n) (t : ℝ) :
    4 * anchored (n t) (d-|d|) = -floorS d := by
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd,sub_self,anchored,intervalIntegral.integral_same,
      floorS,max_eq_right (neg_nonpos.mpr hd)]
    ring
  have he := h.reflected_anchor t (-d)
  have hz : anchored (n t) 0 = 0 := intervalIntegral.integral_same
  rw [add_neg_cancel,hz] at he
  rw [floorS,max_eq_left (neg_nonneg.mpr hd),abs_of_nonpos hd]
  linarith only [he]

theorem observe_eq (h : FullProfile ε Y n) (t : ℝ) :
    sensor Y t - floorS d =
      2 * (∫ y in Ico (crossLevel d n t) 1, (1-y)*Plan.slope (quantile d n) t y) := by
  rw [(h.weighted_slope_integral t (h.cross_mem t)).2,leftPrimitive,crossLevel,h.quantile_level]
  linarith only [h.anchor_floor t]

end FullProfile
end PeriodicFronts
