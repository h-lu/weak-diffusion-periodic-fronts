module
public import Solutions.MeanTraceFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial weights with a point mass at the low observation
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

structure Weight where
  a : ℝ
  b : ℝ
  edge : ℝ
  shape : 0 ≤ b
  center : b ≤ a
  exterior : 0 ≤ edge

namespace Weight

def eval (D : Weight) (t : ℝ) := density D.a D.b t
def total (D : Weight) (z : ℝ) := amount z D.a D.b + D.edge
def Fits (D : Weight) (z C : ℝ) := Passed z D.a D.b (D.total z) C
def row (D : Weight) (U : ℝ → ℝ) (x y : ℝ) := D.eval y * (U y - U x)

variable (D : Weight)

theorem cont : Continuous D.eval := density_cont _ _

theorem pos (t : ℝ) : 0 ≤ D.eval t := by
  unfold eval density
  exact add_nonneg (sub_nonneg.mpr D.center)
    (mul_nonneg (mul_nonneg (by norm_num) D.shape) (sq_nonneg _))

theorem mass (hz : z ∈ levels) : 0 ≤ D.total z := by
  unfold total amount
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr D.center) hz.1)
    (mul_nonneg D.shape (pow_nonneg hz.1 3))) D.exterior

theorem row_cont (hu : Smooth U) (hz : z ∈ levels) (x : ℝ) :
    ContinuousOn (D.row U x) (Icc 0 z) :=
  D.cont.continuousOn.mul ((show ContinuousOn U (Icc 0 z) from
    fun t ht => (hu t (shorter hz ht)).continuousAt.continuousWithinAt).sub continuousOn_const)

theorem row_int (hu : Smooth U) (hz : z ∈ levels) (x : ℝ) :
    IntegrableOn (D.row U x) (Ico 0 z) :=
  ((D.row_cont hu hz x).integrableOn_Icc).mono_set Ico_subset_Icc_self

theorem row_total (hu : Smooth U) (hz : z ∈ levels) (x : ℝ) :
    (∫ t in Ico 0 z, D.row U x t) - D.edge*U x =
      (∫ t in (0:ℝ)..z, density D.a D.b t * U t) - D.total z * U x := by
  have hc : ContinuousOn U (Icc 0 z) :=
    fun t ht => (hu t (shorter hz ht)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable D.eval volume 0 z := D.cont.intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hz.1]
  simp only [row,mul_sub]
  have hj : IntervalIntegrable (fun t => D.eval t * U t) volume 0 z :=
    (D.cont.continuousOn.mul hc).intervalIntegrable_of_Icc hz.1
  rw [intervalIntegral.integral_sub hj (hi.mul_const _),intervalIntegral.integral_mul_const]
  unfold eval total
  rw [amount_eq hz]
  ring

theorem row_bound (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hx : x ∈ Icc 0 z) (hT : 0 ≤ T) (hC : 0 ≤ C) (hs : cost U z ≤ T^2)
    (hp : D.Fits z C) :
    |(∫ t in Ico 0 z, D.row U x t) - D.edge*U x| ≤ C*T := by
  rw [D.row_total hu hz]
  exact weighted hu hz he D.shape (D.mass hz) hx hT hC hs hp

end Weight

end MeanTrace

end PeriodicFronts
