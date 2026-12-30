module
public import Solutions.MeanTraceEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An ordered test for quadratic spatial weights
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

def moment (a b : ℝ) : Test where
  base := a
  slope t := b*t*B t
  meas := (measurable_const.mul measurable_id).mul B_cont.measurable
  bound := by
    refine ⟨|b|,fun t ht => ?_⟩
    have hh := B_pos (levels_open ht)
    have hu : B t ≤ 1 := sub_le_self _ (sq_nonneg _)
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_pos hh]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ht.1) hu).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht.2.le)

def adjust (z a b k : ℝ) := mix 1 (moment a b) k (point z)

def density (a b t : ℝ) := a-b+3*b*t^2

theorem ordered (z a k : ℝ) (hb : 0 ≤ b) (hz : z ∈ levels) :
    Ordered (adjust z a b k) z := by
  intro t ht u hu
  have hi : u ∈ Icc 0 z := ⟨ht.1.trans hu.1,hu.2⟩
  simp only [adjust,mix,moment,point,ht.2,hu.2,ite_true]
  linarith only [mul_le_mul_of_nonneg_left (B_anti (shorter hz ht) (shorter hz hi) hu.1)
    (mul_nonneg hb (mul_nonneg ht.1 hi.1))]

theorem density_cont (a b : ℝ) : Continuous (density a b) := by
  unfold density
  fun_prop

theorem moment_integral (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (a b : ℝ) :
    read z U (moment a b) = ∫ t in (0:ℝ)..z, density a b t * U t := by
  have hc : ContinuousOn U (Icc 0 z) := fun t ht => (hu t (shorter hz ht)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => density a b t * U t) volume 0 z := ((density_cont a b).continuousOn.mul hc).intervalIntegrable_of_Icc hz.1
  have hd (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt (fun y => b*y*B y*U y)
        (readAt U (moment a b) t - density a b t * U t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).mul (B_deriv t)).mul
      (hu.d (shorter hz ht))).congr_deriv ?_
    simp only [readAt,moment,density,B,Pi.mul_apply]
    ring
  rw [TraceCost.read,← sub_eq_zero,← intervalIntegral.integral_sub (read_int hu _ le_rfl hz hz.1) hi,
    integrate (U := fun y => b*y*B y*U y) hz.1 ((read_int hu (moment a b) le_rfl hz hz.1).sub hi)
      (fun t ht => (hd t ht).continuousAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))]
  simp [he]

theorem adjust_integral (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0) (a b k : ℝ) :
    read z U (adjust z a b k) = ∫ t in (0:ℝ)..z, density a b t * U t := by
  rw [adjust,read_mix hu hz,read_end hu hz he,moment_integral hu hz he]
  ring

end MeanTrace

end PeriodicFronts
