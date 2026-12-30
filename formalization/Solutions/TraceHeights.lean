module
public import Solutions.TraceColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global linear and short constant bounds for the evaluation norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def height (x : ℝ) := 1178/1000 + 216/1000*distance x

theorem height_pos (hx : x ∈ levels) : 0 < height x :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Reset.distance_nonneg hx))

theorem tail_log_two (hz : z ∈ levels) (x : ℝ) :
    tailLog z x ≤ log 2 - log (1+x) :=
  sub_le_sub (Real.log_le_log (by linarith only [hz.1]) (by linarith only [hz.2])) le_rfl

theorem tail_linear (hz : z ∈ levels) (hx : x ∈ levels) :
    tailLog z x ≤ 2/(1+x)-1 := by
  refine (tail_log_two hz x).trans ?_
  have hh : 0 < 1+x := by linarith only [hx.1]
  rw [← Real.log_div (by norm_num) hh.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_short (hx : x ∈ levels) (h : x ≤ 4/5) :
    distance x ≤ 2*log (1+x) := by
  have hu := hx.1
  have hh : 0 < 1+x := by linarith
  have h₂ : x^2 ≤ (4/5:ℝ)^2 := pow_le_pow_left₀ hu h _
  have h₃ : x^3 ≤ (4/5:ℝ)^3 := pow_le_pow_left₀ hu h _
  have hp : 1 ≤ (1-x)*(1+x)^3 := by
    linarith only [mul_nonneg hu (show 0 ≤ 2-2*x^2-x^3 by linarith only [h₂,h₃])]
  have he := Real.log_nonneg hp
  rw [Real.log_mul (sub_pos.mpr hx.2).ne' (pow_ne_zero _ hh.ne'),Real.log_pow] at he
  rw [Reset.distance_log hx]
  norm_num at he
  linarith only [he]

theorem short_diag (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (h : x ≤ 4/5) :
    diag z x ≤ (1178/1000:ℝ)^2 := by
  refine (diag_upper hz hp hx).trans ?_
  linarith only [log_short (shorter hz hx) h,tail_log_two hz x,Real.log_two_lt_d9]

theorem mid_dist (hx : x ∈ levels) (h : x ≤ 19/20) : distance x ≤ 2 := by
  have hu : 0 < 1+x := by linarith only [hx.1]
  have hv := sub_pos.mpr hx.2
  have hh : (1+x)/(1-x) ≤ (2:ℝ)^5 * (5/4) := by
    rw [div_le_iff₀ hv]
    linarith only [h]
  have he := Real.log_le_log (div_pos hu hv) hh
  rw [Real.log_div hu.ne' hv.ne',Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at he
  rw [Reset.distance_log hx]
  norm_num at he
  linarith only [he,Real.log_two_lt_d9,
    Real.log_le_sub_one_of_pos (show 0 < (5/4:ℝ) by norm_num)]

theorem linear_diag (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) :
    diag z x ≤ height x ^ 2 := by
  have hi := shorter hz hx
  have he := Reset.distance_nonneg hi
  unfold height
  rcases le_total x (4/5) with h|h
  · exact (short_diag hz hp hx h).trans
      (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (by positivity)) _)
  refine (diag_upper hz hp hx).trans ?_
  have hu : 0 < 1+x := by linarith only [hi.1]
  rcases le_total x (19/20) with h'|h'
  · have ht : tailLog z x ≤ 1/9 := by
      refine (tail_linear hz hi).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ hu]
      linarith only [h]
    linarith only [ht,mid_dist hi h',sq_nonneg (distance x)]
  have ht : tailLog z x ≤ 1/39 := by
    refine (tail_linear hz hi).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hu]
    linarith only [h']
  linarith only [ht,sq_nonneg (216/1000*distance x - (1-2*(1178/1000)*(216/1000))/(2*(216/1000)))]

end TraceCost

end PeriodicFronts
