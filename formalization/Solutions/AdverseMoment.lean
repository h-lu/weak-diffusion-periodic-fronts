module
public import Solutions.JumpSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the lower and upper observation costs before the level average
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Reset
open Cubic
variable {d s t x y a b c : ℝ} {f : Shape} {w : ℝ → ℝ}

variable {a₁ a₂ b₁ b₂ p : ℝ} {F : ℝ → ℝ}

def charge (w : ℝ → ℝ) (a₁ a₂ b₁ b₂ t : ℝ) :=
  a₁*(extent t*nMinus w t) + a₂*nMinus w t +
  (b₁*nPlus w t + b₂*((1-t)*nPlus w t))

theorem charge_int (hw : Speed w)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (hc : 0 ≤ b₁) (hd : 0 ≤ b₂) :
    IntervalIntegrable (charge w a₁ a₂ b₁ b₂) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, charge w a₁ a₂ b₁ b₂ t) ≤
      255/1000*a₁ + 105/1000*a₂ + (239/1000*b₁ + 23/1000*b₂) := by
  obtain ⟨c,h⟩ := exists_cut hw
  have hi : IntervalIntegrable (fun t => extent t*nMinus w t) volume 0 1 :=
    (arsinh_moment hw).1
  have hj := on_segment (minus_int hw) le_rfl le_rfl zero_le_one
  have hk := on_segment (plus_int hw) le_rfl le_rfl zero_le_one
  have hl := on_segment ((plus_int hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) from
      continuousOn_const.sub (continuousOn_id' _)) isCompact_Icc) le_rfl le_rfl zero_le_one
  have hn := (hi.const_mul a₁).add (hj.const_mul a₂)
  have hp := (hk.const_mul b₁).add (hl.const_mul b₂)
  refine ⟨hn.add hp,?_⟩
  unfold charge
  refine (intervalIntegral.integral_add hn hp).trans_le ?_
  rw [intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_add (hk.const_mul _) (hl.const_mul _)]
  simp only [intervalIntegral.integral_const_mul,extent]
  linarith only [mul_le_mul_of_nonneg_left (arsinh_moment hw).2 ha,
    mul_le_mul_of_nonneg_left (mass_bounds hw).1 hb,
    mul_le_mul_of_nonneg_left (mass_bounds hw).2 hc,
    mul_le_mul_of_nonneg_left h.moment_plus hd]

theorem adverse_jump (hf : f.Valid d) (hw : Speed w) (hy : y ∈ levels)
    (hp : 0 ≤ p) (hF : ContinuousOn F (Icc 0 1)) (h₀ : ∀ t, 0 ≤ F t)
    (ha : 0 ≤ a₁) (hb : 0 ≤ a₂) (hc : 0 ≤ b₁) (hd : 0 ≤ b₂)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, p*U f w y*F t ≤ a₁*extent t + a₂)
    (hr : ∀ t ∈ Ioo (0:ℝ) 1, 387/1000 ≤ t → p*V f w y*F t ≤ b₁+b₂*(1-t)) :
    -(255/1000*a₁ + 105/1000*a₂ + (239/1000*b₁ + 23/1000*b₂)) ≤
      p * (∫ t in Icc (0:ℝ) 1, coeff f w y t*F t) := by
  obtain ⟨hi,hj⟩ := charge_int hw ha hb hc hd
  have hk := on_segment (act_integrable hf hw hy hF) le_rfl le_rfl zero_le_one
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  refine (neg_le_neg hj).trans ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    hi.neg (hk.const_mul p) (fun t ht => ?_)
  have h₁ := mul_le_mul_of_nonneg_right (hl t ht) (nMinus_nonneg w t)
  have h₂ : p*V f w y*F t*nPlus w t ≤ (b₁+b₂*(1-t))*nPlus w t := by
    rcases lt_or_ge t (387/1000) with he|he
    · rw [plus_zero hw ⟨ht.1,he⟩,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (hr t ht he) (nPlus_nonneg w t)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coeff_bound hf hw hy (Ioo_subset_Icc_self ht)) (h₀ t)) hp
  change -charge w a₁ a₂ b₁ b₂ t ≤ p * (coeff f w y t*F t)
  unfold charge
  linarith only [hh,h₁,h₂]

end Reset

end PeriodicFronts
