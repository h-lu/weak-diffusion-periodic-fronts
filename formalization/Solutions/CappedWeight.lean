module
public import Solutions.CoreTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A smooth bounded weight on both physical tails
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

def spread (ν x : ℝ) := exp (ν*x) + exp (-(ν*x))
def cut (ν r x : ℝ) := spread ν x / (exp r + spread ν x)

theorem spread_pos (ν x : ℝ) : 0 < spread ν x := by unfold spread; positivity

theorem spread_bounds (hν : 0 ≤ ν) (x : ℝ) :
    exp (ν*|x|) ≤ spread ν x ∧ spread ν x ≤ 2*exp (ν*|x|) := by
  have ha := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hν)
  have hb := exp_le_exp.mpr (show -(ν*x) ≤ ν*|x| from
    by linarith only [mul_le_mul_of_nonneg_left (neg_le_abs x) hν])
  unfold spread
  refine ⟨?_,by linarith only [ha,hb]⟩
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hx,mul_neg]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem cut_pos (ν r x : ℝ) : 0 < cut ν r x :=
  div_pos (spread_pos _ _) (add_pos (exp_pos _) (spread_pos _ _))

theorem cut_lt (ν r x : ℝ) : cut ν r x < 1 := by
  exact (div_lt_one (add_pos (exp_pos _) (spread_pos _ _))).mpr
    (lt_add_of_pos_left _ (exp_pos _))

theorem cut_cont (ν r : ℝ) : Continuous (cut ν r) := by
  have hs : Continuous (spread ν) := by unfold spread; fun_prop
  exact hs.div (continuous_const.add hs) fun x =>
    (add_pos (exp_pos r) (spread_pos ν x)).ne'

theorem cut_le_exp (hν : 0 ≤ ν) (r x : ℝ) :
    cut ν r x ≤ 2*exp (ν*|x| - r) := by
  rw [Real.exp_sub,← mul_div_assoc]
  exact div_le_div₀ (by positivity) (spread_bounds hν x).2 (exp_pos r)
    (le_add_of_nonneg_right (spread_pos ν x).le)

theorem cut_ge_half (hν : 0 ≤ ν) (h : r ≤ ν*|x|) :
    1/2 ≤ cut ν r x := by
  unfold cut
  rw [le_div_iff₀ (add_pos (exp_pos _) (spread_pos _ _))]
  linarith only [(exp_le_exp.mpr h).trans (spread_bounds hν x).1]

theorem cut_rescale (hν : 0 ≤ ν) (h : ν*|x| ≤ r) :
    exp (ν*|x|) ≤ 2*exp r*cut ν r x := by
  have he := exp_le_exp.mpr h
  have hs := (spread_bounds hν x).1
  unfold cut
  rw [← mul_div_assoc,le_div_iff₀ (add_pos (exp_pos _) (spread_pos _ _))]
  linarith only [mul_le_mul_of_nonneg_right hs (exp_pos r).le,
    mul_le_mul_of_nonneg_right he (spread_pos ν x).le]

end Attract

end PeriodicFronts
