module
public import Solutions.ResidualFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise comparison with the quadratic reference weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

theorem eval_mono (D : MeanTrace.Weight) (hl : 0 ≤ l) (hy : l ≤ y) :
    D.eval l ≤ D.eval y := by
  unfold Weight.eval MeanTrace.density
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hy 2)
    (mul_nonneg (by norm_num) D.shape)) _

variable (h : RationalResponse.Caps d f w a c)
include h
variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem joint_row (hy : y ∈ levels) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ TrialFlow.project d f w * (B y*Sweep.reach f))
    (hv' : v ≤ press f w y * (B y*Sweep.reach f)) :
    firstRow d f w y ≤ |press f w y - TrialFlow.project d f w| *
      min a (c*RationalResponse.factor u v) * (TrialFlow.trial d f w).Ni := by
  refine (le_abs_self _).trans ?_
  rw [mul_min_of_nonneg _ _ (abs_nonneg _),
    min_mul_of_nonneg _ _ (Ni_nonneg d f w)]
  refine le_min ?_ ?_
  · rw [mul_assoc]
    exact h.row_flat hf hw hy
  · refine (LateTrace.row h hf hw hy hu hv hu' hv').trans_eq ?_
    ring

theorem point (hr : Regular f w) (hy : y ∈ Ico 0 (f.z sLow)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ TrialFlow.project d f w * (B y*Sweep.reach f))
    (hv' : v ≤ press f w y * (B y*Sweep.reach f))
    (hs : 0 ≤ s) (hm : min a (c*RationalResponse.factor u v) ≤ D.eval y + s)
    (hh : √(distance (f.z sLow)/4+7/10) ≤ H) :
    excess d f w D y ≤ s * H * (TrialFlow.trial d f w).Ni^2 := by
  have hi := Ni_nonneg d f w
  have he := (joint_row h hf hw (short (hf.level low_band) hy) hu hv hu' hv').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hi)
  have hx := (RationalResponse.step (d := d) hf hw hr (Ico_subset_Icc_self hy)).trans
    (mul_le_mul_of_nonneg_right hh hi)
  rw [excess,Pi.sub_apply,weighted]
  linarith only [he,mul_le_mul_of_nonneg_right hx (mul_nonneg hs hi)]

end Residual

end PeriodicFronts
