module
public import Solutions.CrossingDistance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact first moment of the inverse hyperbolic coordinate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

open Stationary

/-- The inverse hyperbolic coordinate as a difference of logarithms. -/
theorem distance_log (hx : x ∈ levels) :
    distance x = (log (1+x)-log (1-x))/2 := by
  let F := fun y : ℝ => (log (1+y)-log (1-y))/2
  have hd {y : ℝ} (hy : y ∈ openLevels) : HasDerivAt F (1/B y) y := by
    have ha : 0 < 1+y := by linarith only [hy.1]
    have hb := sub_pos.mpr hy.2
    refine ((((hasDerivAt_id' y).const_add 1).log ha.ne').fun_sub
      (((hasDerivAt_id' y).const_sub 1).log hb.ne')).div_const 2 |>.congr_deriv ?_
    rw [Green.B_split]
    field_simp
    <;> ring
  have hu {y : ℝ} (hy : y ∈ openLevels) : HasDerivAt distance (1/B y) y :=
    level_primitive_deriv B_inverse_smooth.continuousOn hy
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    (fun _ hy => (hu hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hd hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hu hy).deriv.trans (hd hy).deriv.symm)
    (levels_open zero_level) (by simp [distance,anchored,F]) (levels_open hx)

theorem distance_asinh (hx : x ∈ levels) :
    distance x = arsinh (2*x/B x)/2 := by
  have hb := B_pos (levels_open hx)
  have hl : 0 < 1+x := by linarith only [hx.1]
  have hr := sub_pos.mpr hx.2
  have he : √(1+(2*x/B x)^2) = (1+x^2)/B x := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    unfold B
    ring
  rw [distance_log hx,← Real.log_div hl.ne' hr.ne',Real.arsinh,he]
  congr 2
  rw [Green.B_split]
  field_simp
  <;> ring

theorem distance_nonneg (hx : x ∈ levels) : 0 ≤ distance x := by
  rw [distance_asinh hx]
  exact div_nonneg (Real.arsinh_nonneg_iff.mpr
    (div_nonneg (mul_nonneg (by norm_num) hx.1) (B_pos (levels_open hx)).le)) (by norm_num)

theorem distance_inc : StrictMonoOn distance levels := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ hx => (distance_rate hx).continuousAt.continuousWithinAt)
  intro z hz
  have hi := interior_subset hz
  rw [(distance_rate hi).deriv]
  exact one_div_pos.mpr (B_pos (levels_open hi))

theorem distance_difference (hx : x ∈ levels) (hy : y ∈ levels) (h : x ≤ y) :
    distance y - distance x ≤ (y-x)/B y := by
  let F := fun u => u/B y - distance u
  have sub : Icc x y ⊆ levels := fun z hz => ⟨hx.1.trans hz.1,hz.2.trans_lt hy.2⟩
  have hd {u : ℝ} (hu : u ∈ Icc x y) :
      HasDerivAt F (1/B y - 1/B u) u :=
    ((hasDerivAt_id' u).div_const _).fun_sub (distance_rate (sub hu))
  have hm : MonotoneOn F (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hu => (hd hu).continuousAt.continuousWithinAt)
      (fun _ hu => (hd (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have hi := interior_subset hu
    rw [(hd hi).deriv]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (B_pos (levels_open hy))
      (B_anti (sub hi) hy hi.2))
  have he := hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  dsimp only [F] at he
  rw [sub_div]
  linarith only [he]

theorem distance_integral :
    IntegrableOn distance levels ∧ (∫ x in levels, distance x) = log 2 := by
  have ha : IntervalIntegrable (fun x : ℝ => log (1+x)) volume 0 1 := by
    simpa [show (2:ℝ)-1 = 1 by norm_num] using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 2)).comp_add_left 1
  have hb : IntervalIntegrable (fun x : ℝ => log (1-x)) volume 0 1 := by
    simpa [show (2:ℝ)-1 = 1 by norm_num] using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have hc := (ha.sub hb).div_const 2
  have he : EqOn distance (fun x => (log (1+x)-log (1-x))/2) levels :=
    fun _ hx => distance_log hx
  constructor
  · exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp hc).congr_fun
      he.symm measurableSet_Ico
  rw [levels,setIntegral_congr_fun measurableSet_Ico he,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_div,
    intervalIntegral.integral_sub ha hb,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,integral_log,integral_log]
  norm_num
  <;> ring

end Reset

end PeriodicFronts
