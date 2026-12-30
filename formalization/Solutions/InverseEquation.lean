module
public import Solutions.InversePosition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Evolution of the position and its spatial derivative in (2.7)
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set MeasureTheory Filter Real Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η y : ℝ} {Y : ℝ → X d} {n : ST}

theorem smooth_derivAt {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

namespace FullProfile

theorem slope_smooth (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (Plan.slope (quantile d n) t) y :=
  smooth_derivAt (h.quantile_space t hy)

theorem pressure_smooth (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    ContDiffAt ℝ ∞ (inverseSlope (quantile d n) t) y :=
  contDiffAt_const.div (h.slope_smooth t hy) (h.slope_pos t hy).ne'

theorem pressure_deriv (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (inverseSlope (quantile d n) t)
      (2 * (deriv (deriv (n t)) (d+quantile d n t y) * Plan.slope (quantile d n) t y)) y := by
  have hc : Differentiable ℝ (deriv (n t)) :=
    (h.classical.2.2.2.2 _ (mem_univ t)).2.1.differentiable_deriv_two
  have hg := ((h.quantile_space t hy).differentiableAt (by simp)).hasDerivAt
  refine ((((hc _).hasDerivAt.comp y (hg.const_add d))).const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  exact h.pressure_eq t hz

theorem position_time (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun r => quantile d n r y)
      (y * F (electric Y t) - ε * deriv (inverseSlope (quantile d n) t) y) t := by
  have ht := ((h.quantile_time t hy).differentiableAt (by simp)).hasDerivAt
  have hl := plane_derivative (x := quantile d n t y) (t := t) (f := Function.uncurry (levelFn d n))
    (h.level_smooth.differentiable (by simp) _) (h.level_time t (quantile d n t y))
    (h.level_space t (quantile d n t y))
  have he := (hl.comp_hasDerivAt (f := fun s => (s,quantile d n s y)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) ht)).unique
    ((hasDerivAt_const t y).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      h.level_quantile s hy))
  rw [twoPartials_apply,mul_one] at he
  refine ht.congr_deriv ?_
  rw [(h.pressure_deriv t hy).deriv,h.slope_eq t hy]
  have hp := h.pos t (d + quantile d n t y)
  have hm := h.level_quantile t hy
  unfold levelFn at hm
  have h₁ : 1-2*n t (d+quantile d n t y) = -y := by linarith
  rw [h₁] at he
  field_simp
  linarith only [he]

theorem slope_time (h : FullProfile ε Y n) (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun r => Plan.slope (quantile d n) r y)
      (F (electric Y t) - ε * deriv (deriv (inverseSlope (quantile d n) t)) y) t := by
  have hm := mixed_partials (h.quantile_smoothAt t hy) (by
    filter_upwards [prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hy)] with p hp
    exact (h.quantile_smoothAt p.1 hp.2).differentiableAt (by simp))
  refine hm.congr_deriv ?_
  have he : (fun z => deriv (fun r => quantile d n r z) t) =ᶠ[𝓝 y]
      fun z => z * F (electric Y t) - ε * deriv (inverseSlope (quantile d n) t) z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (h.position_time t hz).deriv
  have hd := ((smooth_derivAt (h.pressure_smooth t hy)).differentiableAt (by simp)).hasDerivAt
  exact he.deriv_eq.trans
    ((((hasDerivAt_id' y).mul_const _).fun_sub (hd.const_mul ε)).deriv.trans
      (by rw [one_mul]))


theorem sensor_rate (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (sensor Y) (B (crossLevel d n t) * F (electric Y t) +
      2 * ε * inverseSlope (quantile d n) t (crossLevel d n t)) t := by
  refine (h.sensor_deriv hc hε hη t).congr_deriv ?_
  rw [h.pressure_eq t (levels_open (h.cross_mem t)),crossLevel,h.quantile_level,B,levelFn]
  rcases le_total 0 d with hd|hd
  · have hs := h.symm t d
    have hp := slope_symmetric ((h.space t).differentiable (by simp)) (h.symm t) d
    rw [sub_self] at hs hp
    rw [abs_of_nonneg hd,hs,hp]
    ring
  rw [abs_of_nonpos hd,add_neg_cancel]
  ring

theorem centre_rate (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (centredMass (base ∘ Y) n) (F (electric Y t) +
      2 * ε * inverseSlope (quantile d n) t 0) t := by
  rw [h.pressure_eq t (levels_open zero_level),h.quantile_zero,add_zero]
  exact (h.centre_deriv hc hε hη t).congr_deriv (by ring)

end FullProfile
end PeriodicFronts
