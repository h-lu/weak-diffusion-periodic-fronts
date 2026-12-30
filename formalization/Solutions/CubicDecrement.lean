module
public import Solutions.CubicFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Upper envelope for the drop of the true reciprocal speed sum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

def bend (t : ℝ) := (972/1000)*√t

def envelope (t : ℝ) := 38/100 * (bend t / (1+bend t)) - 61/1000*t

theorem bend_nn (t : ℝ) : 0 ≤ bend t := by unfold bend; positivity

theorem left_drop (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1) :
    1 / |F (m sLow)| - 1 / |F (m (level t))| ≤
      38/100 * (bend t / (1+bend t)) := by
  let a := -eL
  let d := eL - m (level t)
  have ha : 3762/10000 < a := by unfold a eL; linarith only [inv_bounds.1]
  have hp : 0 < a := by linarith only [ha]
  have hd : 0 ≤ d := sub_nonneg.mpr (h.2.2 _ (level_mem ht)).2.1
  have hv : 0 ≤ bend t := bend_nn t
  have hda : d ≤ a * bend t := by
    refine (left_shift h ht).trans ?_
    unfold bend
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.sqrt_nonneg t)
  have h₁ : 1 / (7*a) ≤ 38/100 := (div_le_iff₀ (by positivity)).mpr (by linarith only [ha])
  have h₂ : d / (a+d) ≤ bend t / (1+bend t) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hda])
  rw [abs_of_neg (h.signs low_band).1,abs_of_neg (h.signs (level_mem ht)).1,
    left_base h, F,F,show m (level t) = -(a+d) by unfold a d; ring]
  change 1 / (-(7*eL)) - 1 / (-(7 * -(a+d))) ≤ _
  rw [show -(7*eL) = 7*a by unfold a; ring,show -(7 * -(a+d)) = 7*(a+d) by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂ (by positivity) (by norm_num))
  field_simp
  ring

theorem right_gain (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1) :
    61/1000*t ≤ 1/F (p (level t)) - 1/F (p sLow) := by
  have hp := outer_signs.2.trans_le (h.2.2 _ (level_mem ht)).2.2.2
  have ha := outer_signs.2.trans_le (h.2.2 _ low_band).2.2.2
  have he : p (level t) ≤ p sLow := by
    linarith only [right_shift h ht,mul_nonneg width_pos.le ht.1]
  have hb : p sLow ≤ 573/1000 := by rw [right_base h]; linarith only [inv_bounds.2]
  have hq := mul_le_mul (he.trans hb) hb ha.le (by norm_num)
  have hq' : 61/1000*(7*p (level t)*p sLow) ≤ width/9 := by
    linarith only [hq,width_bounds.1]
  unfold F
  rw [show 1/(7*p (level t)) - 1/(7*p sLow) =
    (p sLow-p (level t))/(7*p (level t)*p sLow) by field_simp,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hq' ht.1,right_shift h ht]

theorem decrement_le (hw : Speed w) (ht : t ∈ Icc (0:ℝ) 1) :
    W w 0 - W w t ≤ envelope t := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  simp only [W,level_zero,speedSum,envelope]
  linarith only [left_drop h ht,right_gain h ht]

end Cubic

end PeriodicFronts
