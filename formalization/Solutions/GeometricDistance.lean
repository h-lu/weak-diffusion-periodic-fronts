module
public import Solutions.ResidualPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-!
# Geometric mean estimate for the distance between levels
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cross_ratio (ha : 0 < a) (hab : a ≤ b) :
    (log b-log a) * √(a*b) ≤ b-a := by
  have hb := ha.trans_le hab
  have hx := sqrt_pos.mpr ha
  have hy := sqrt_pos.mpr hb
  have ht : 0 < √b / √a := div_pos hy hx
  have hv := Real.self_le_sinh_iff.mpr
    (log_nonneg ((one_le_div hx).mpr (sqrt_le_sqrt hab)))
  rw [sinh_log ht,log_div hy.ne' hx.ne',log_sqrt hb.le,log_sqrt ha.le] at hv
  have he : (√b/√a-(√b/√a)⁻¹)*(√a*√b) = b-a := by
    rw [inv_div]
    calc
      _ = (√b)^2-(√a)^2 := by field_simp
      _ = _ := by rw [sq_sqrt hb.le,sq_sqrt ha.le]
  rw [sqrt_mul ha.le]
  linarith only [he,mul_le_mul_of_nonneg_right hv (mul_pos hx hy).le]

theorem distance_pair (hx : x ∈ levels) (hy : y ∈ levels) (he : x ≤ y) :
    (distance y-distance x)*((1+x)*√((1-y)*(1-x))) ≤ y-x := by
  have h₁ := add_pos_of_pos_of_nonneg one_pos hx.1
  have h₂ := add_pos_of_pos_of_nonneg one_pos hy.1
  have h₃ := sub_pos.mpr hy.2
  have h₄ := sub_pos.mpr hx.2
  have hh := cross_ratio (mul_pos h₁ h₃) (b := (1+y)*(1-x)) (by linarith only [he])
  rw [log_mul h₂.ne' h₄.ne',log_mul h₁.ne' h₃.ne'] at hh
  have hm : (1+x)*√((1-y)*(1-x)) ≤ √((1+x)*(1-y)*((1+y)*(1-x))) := by
    rw [le_sqrt (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (mul_pos h₁ (mul_pos h₃ h₄)).le]
  have hu := mul_le_mul_of_nonneg_left hm
    (sub_nonneg.mpr (Reset.distance_inc.monotoneOn hx hy he))
  refine hu.trans ?_
  rw [Reset.distance_log hx,Reset.distance_log hy]
  linarith only [hh]

end GeometricLoss

end PeriodicFronts
