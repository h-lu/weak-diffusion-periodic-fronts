module
public import Solutions.CubicDecrement
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic majorant and rational upper bounds at the cut
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

def logWeight (t : ℝ) := log (2/t)/2

def correction (t : ℝ) := 38/100 * log (1+bend t) - (61/1000)*t/2

def cumulative (w : ℝ → ℝ) (t : ℝ) :=
  logWeight t * (W w 0 - W w t) + correction t

theorem logWeight_nn (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ logWeight t :=
  div_nonneg (Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith only [ht.2]))) (by norm_num)

theorem arsinh_le_log (ht : t ∈ Ioc (0:ℝ) (388/1000)) :
    arsinh ((90/100)/t) / 2 ≤ logWeight t := by
  have hp := ht.1
  have h₁ : √(1+((90/100)/t)^2) ≤ (11/10)/t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have h₂ := pow_le_pow_left₀ hp.le ht.2 2
    field_simp
    linarith only [h₂]
  refine div_le_div_of_nonneg_right ?_ (show (0:ℝ) ≤ 2 by norm_num)
  rw [Real.le_log_iff_exp_le (by positivity),Real.exp_arsinh]
  refine (add_le_add le_rfl h₁).trans_eq ?_
  ring

theorem log_ratio : log (2/(387/1000)) ≤ 1643/1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1643/1000) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem log_bend : log (1+(972/1000)*(623/1000)) ≤ 474/1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 474/1000) 5)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem Cut.cumulative_bound (h : Cut w c) : cumulative w c ≤ 255/1000 := by
  have h₁ : logWeight c ≤ (1643/1000)/2 :=
    div_le_div_of_nonneg_right
      ((Real.log_le_log (by have := h.in_unit.1; positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h.loc.1)).trans log_ratio)
      (by norm_num)
  have h₂ : W w 0 - W w c ≤ 105/1000 :=
    h.mass_minus.symm.trans_le (mass_bounds h.speed).1
  have h₃ : √c ≤ 623/1000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    linarith only [h.loc.2]
  have h₄ : log (1+bend c) ≤ 474/1000 :=
    (Real.log_le_log (by have := bend_nn c; positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by norm_num)))).trans log_bend
  unfold cumulative correction
  linarith only [mul_le_mul h₁ h₂ (sub_nonneg.mpr (h.minimum ⟨le_rfl,zero_le_one⟩))
    (by norm_num),h₄,h.loc.1]

end Cubic

end PeriodicFronts
