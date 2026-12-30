module
public import Solutions.ResetAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two adverse parts of the signed observation law
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

def tailPlus (w : ℝ → ℝ) (t : ℝ) := (1+5/2*(1-t))*nPlus w t

theorem tailPlus_int (hw : Speed w) : IntegrableOn (tailPlus w) (Icc (0:ℝ) 1) :=
  (plus_int hw).continuousOn_mul
    (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_id' _)))) isCompact_Icc

theorem tailPlus_cost (hw : Speed w) :
    (∫ t in (0:ℝ)..1, tailPlus w t) ≤ 297/1000 := by
  obtain ⟨c,hc⟩ := exists_cut hw
  have hi := (plus_int hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) from
      continuousOn_const.sub (continuousOn_id' _)) isCompact_Icc
  have hj := on_segment hi le_rfl le_rfl zero_le_one
  have he : tailPlus w = fun t => nPlus w t + 5/2*((1-t)*nPlus w t) := by
    ext t
    unfold tailPlus
    ring
  rw [he,intervalIntegral.integral_add
    (on_segment (plus_int hw) le_rfl le_rfl zero_le_one) (hj.const_mul _),
    intervalIntegral.integral_const_mul]
  linarith only [(mass_bounds hw).2,hc.moment_plus]

variable {F : ℝ → ℝ}

structure Test (F : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 1)
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ F t
  early : ∀ t ∈ Icc (0:ℝ) 1, F t ≤ 2*a
  late : ∀ t ∈ Icc (0:ℝ) 1, 387/1000 ≤ t → F t ≤ (1+5/2*(1-t))*b

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem adverse (hy : y ∈ levels) (h : Test F a b) (ht : t ∈ Ioo (0:ℝ) 1) :
    - (2*U f w y*a*nMinus w t) - V f w y*b*tailPlus w t ≤ coeff f w y t * F t := by
  have hi := Ioo_subset_Icc_self ht
  have h₁ := mul_le_mul_of_nonneg_left (h.early t hi)
    (mul_nonneg (nMinus_nonneg w t) (U_pos hf hw hy).le)
  have h₂ : nPlus w t * V f w y * F t ≤ V f w y * b * tailPlus w t := by
    rcases lt_or_ge t (387/1000) with he|he
    · simp only [tailPlus,plus_zero hw ⟨ht.1,he⟩,zero_mul,mul_zero,le_refl]
    unfold tailPlus
    linarith only [mul_le_mul_of_nonneg_left (h.late t hi he)
      (mul_nonneg (nPlus_nonneg w t) (V_pos hf hw hy).le)]
  exact le_trans (by linarith only [h₁,h₂])
    (mul_le_mul_of_nonneg_right (coeff_bound hf hw hy hi) (h.nonneg t hi))

theorem interior_lower (hy : y ∈ levels) (h : Test F a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(210/1000*U f w y*a) - 297/1000*V f w y*b ≤
      ∫ t in Icc (0:ℝ) 1, coeff f w y t * F t := by
  have hi := (on_segment (minus_int hw) le_rfl le_rfl zero_le_one).const_mul (2*U f w y*a)
  have hj := (on_segment (tailPlus_int hw) le_rfl le_rfl zero_le_one).const_mul (V f w y*b)
  have hk := on_segment (act_integrable hf hw hy h.cont) le_rfl le_rfl zero_le_one
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hi.neg.sub hj) hk (fun _ ht => adverse hf hw hy h ht)
  refine le_trans ?_ hh
  rw [intervalIntegral.integral_sub hi.neg hj]
  simp only [Pi.neg_apply]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (mass_bounds hw).1
    (mul_nonneg (U_pos hf hw hy).le ha),mul_le_mul_of_nonneg_left (tailPlus_cost hw)
      (mul_nonneg (V_pos hf hw hy).le hb)]

theorem act_lower (hy : y ∈ levels) (h : Test F a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (629/1000 * F 0 - 210/1000*a) * U f w y +
    (763/1000 * F 1 - 297/1000*b) * V f w y ≤ act f w y F := by
  unfold act
  linarith only [interior_lower hf hw hy h ha hb,
    mul_le_mul_of_nonneg_right (W_ends hw).1.1.le
      (mul_nonneg (U_pos hf hw hy).le (h.nonneg 0 ⟨le_rfl,zero_le_one⟩)),
    mul_le_mul_of_nonneg_right (W_ends hw).2.1.le
      (mul_nonneg (V_pos hf hw hy).le (h.nonneg 1 ⟨zero_le_one,le_rfl⟩))]

end Reset

end PeriodicFronts
