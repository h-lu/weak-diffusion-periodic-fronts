module
public import Solutions.ResetStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuity and common spatial majorants for the linearized evolution
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {g u v : ℝ → ℝ} {C : ℝ}
namespace Law
variable (h : Law d f w v)
include h

open Green

theorem row_dual (hu : Domain u) (hy : y ∈ levels) :
    IntegrableOn (fun x => Q f w y x * dual u x) levels :=
  weighted_row_integrable (D := cap f) (Q_row_cont h.valid h.speed hy)
    hu.regular.dual_cont (fun _ hx =>
      ⟨h.transition.nonneg _ hy _ hx,Q_upper h.valid h.speed hy hx⟩) hu.moment

theorem row_bound (u : ℝ → ℝ) (hy : y ∈ levels) (hx : x ∈ levels) :
    |Q f w y x * dual u x| ≤ cap f * |(1-x)*dual u x| := by
  rw [abs_mul,abs_of_nonneg (h.transition.nonneg _ hy _ hx),abs_mul,
    abs_of_pos (sub_pos.mpr hx.2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Q_upper h.valid h.speed hy hx) (abs_nonneg _)

theorem sample_cont (hu : Domain u) : ContinuousOn (sample f w u) levels := by
  have hc : ContinuousOn (fun y => ∫ x in levels, Q f w y x * dual u x) levels := by
    refine continuousOn_of_dominated (bound := fun x => cap f * |(1-x)*dual u x|)
      (fun _ hy => (h.row_dual hu hy).aestronglyMeasurable)
      (fun y hy => ?_) (hu.moment.abs.const_mul _) ?_
    · exact LevelTransition.ae_level.mono (fun x hx => by
        rw [Real.norm_eq_abs]
        exact h.row_bound u hy hx)
    exact LevelTransition.ae_level.mono (fun x hx =>
      (Q_col_cont h.valid h.speed x hx).mul continuousOn_const)
  exact hc.congr (fun _ hy => (h.sample_Q hu hy).symm)

theorem linear_cont (hu : Domain u) : ContinuousOn (linear f w u) levels := by
  have hc : ContinuousOn (factor f w) levels :=
    (continuousOn_const.mul B_cont.continuousOn).mul (second_spatial h.valid h.speed)
  exact (hc.mul ((h.sample_cont hu).sub hu.regular.dual_cont)).congr
    (fun _ hy => h.generator hu.regular hy)

theorem sample_size (hs : Slice u g C) (hy : y ∈ levels) :
    |sample f w u y| ≤ (cap f * C) * (∫ x in levels, size x ^ 2) := by
  rw [← h.sample_Q hs.domain hy,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
    (h.row_dual hs.domain hy).abs (size_sq_integrable.const_mul _) measurableSet_Ico ?_)
  intro x hx
  refine (h.row_bound u hy hx).trans ?_
  rw [abs_mul,abs_of_pos (sub_pos.mpr hx.2),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hs.dual_bound hx).trans (mul_le_mul_of_nonneg_left (size_le_square hx) hs.pos.le))
      h.cap_pos.le

/-- The constant is independent of the slice. -/
theorem linear_bound (hC : 0 < C) : ∃ D : ℝ, 0 < D ∧
    ∀ u g : ℝ → ℝ, Slice u g C → ∀ y ∈ levels, |linear f w u y| ≤ D*size y := by
  obtain ⟨_,M,_,hM,hb⟩ := second_limits h.valid h.speed
  let A := (cap f*C)*(∫ x in levels, size x ^ 2)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg h.cap_pos.le hC.le)
    (integral_nonneg (fun _ => sq_nonneg _))
  refine ⟨2*M*(A+2*C),by positivity,fun u g hs y hy => ?_⟩
  have h₁ := h.sample_size hs hy
  have h₂ : B y*|sample f w u y| ≤ A*size y :=
    (mul_le_of_le_one_left (abs_nonneg _) (B_le_one y)).trans
      (h₁.trans (le_mul_of_one_le_right hA (size_one hy)))
  have h₃ : B y*|dual u y| ≤ 2*C*size y := by
    linarith only [mul_le_mul_of_nonneg_right (B_upper hy) (abs_nonneg (dual u y)),
      hs.dual_bound hy]
  rw [h.generator hs.regular hy,abs_mul,abs_of_pos (h.factor_pos hy),factor]
  have he : B y*|sample f w u y-dual u y| ≤ (A+2*C)*size y := by
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (abs_sub (sample f w u y) (dual u y))
      (B_pos (levels_open hy)).le]
  have hp := mul_le_mul (hb y hy).2 he
    (mul_nonneg (B_pos (levels_open hy)).le (abs_nonneg _)) hM.le
  linarith only [hp]

end Law

end Reset

end PeriodicFronts
