module
public import Solutions.ProbeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison between the drift direction and both exponential tails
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

theorem tanh_close (x : ℝ) :
    |1-tanh x| ≤ 2*exp (-(2*x)) := by
  have hp := exp_pos x
  have hn := exp_pos (-x)
  have he : exp (-(2*x)) * exp x = exp (-x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [abs_of_pos (sub_pos.mpr (tanh_lt_one _)),Real.tanh_eq,
    sub_div' (add_pos hp hn).ne', div_le_iff₀ (add_pos hp hn)]
  linarith only [he,mul_pos (exp_pos (-(2*x))) hn]

theorem tail_right (h : |1-u| ≤ K*exp (-(2*x))) :
    |(1-2*u)*tanh x+1| ≤ (2+2*K)*exp (-(2*x)) := by
  have ha : |tanh x| ≤ 1 := abs_le.mpr ⟨(neg_one_lt_tanh _).le,(tanh_lt_one _).le⟩
  have hb := mul_le_mul h ha (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [mul_one,← abs_mul] at hb
  rw [show (1-2*u)*tanh x+1 = 1-tanh x + 2*((1-u)*tanh x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb,tanh_close x]

theorem tail_left (h : |u| ≤ K*exp (-(2*x))) :
    |(1-2*u)*tanh (-x)+1| ≤ (2+2*K)*exp (-(2*x)) := by
  have he := tail_right (u := 1-u) (x := x) (K := K) (by rwa [sub_sub_cancel])
  rwa [tanh_neg,show (1-2*u)* -tanh x = (1-2*(1-u))*tanh x by ring]

def farWeight (d ν x : ℝ) := exp (-2*ν*|x-d|)

theorem skew_error {n : ST}
    (hr : ∀ x, 0 ≤ x → |1 - n t (d+x)| ≤ K*exp (-2*ν*x) ∧
      |n t (d-x)| ≤ K*exp (-2*ν*x)) (x : ℝ) :
    |(1-2*n t x)*skew d ν t x + 1| ≤ (2+2*K)*farWeight d ν x := by
  rw [skew,farWeight]
  rcases le_total d x with hl|hl
  · have hi := (hr _ (sub_nonneg.mpr hl)).1
    rw [add_sub_cancel,show -2*ν*(x-d) = -(2*(ν*(x-d))) by ring] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr hl),show -2*ν*(x-d) = -(2*(ν*(x-d))) by ring]
    exact tail_right hi
  have hi := (hr _ (sub_nonneg.mpr hl)).2
  rw [sub_sub_cancel,show -2*ν*(d-x) = -(2*(ν*(d-x))) by ring] at hi
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),show -2*ν*(d-x) = -(2*(ν*(d-x))) by ring,
    show ν*(x-d) = -(ν*(d-x)) by ring]
  exact tail_left hi

end Attract

end PeriodicFronts
