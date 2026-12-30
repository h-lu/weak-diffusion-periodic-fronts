module
public import Solutions.CubicPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact bounds on the two integrated excess speeds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

theorem log_lower {z : ℝ} (hy : 0 < y) (hz : z ∈ Ico (0:ℝ) 1)
    (hxy : (1+z)*y ≤ (1-z)*x) :
    2*(z + z^3/3 + z^5/5) ≤ log x - log y := by
  have hd := sub_pos.mpr hz.2
  have ha : 0 < 1+z := by linarith [hz.1]
  have hx := pos_of_mul_pos_right ((mul_pos ha hy).trans_le hxy) hd.le
  have hl : (1+z)/(1-z) ≤ x/y := (div_le_div_iff₀ hd hy).mpr (by linarith only [hxy])
  have hm := Real.log_le_log (div_pos ha hd) hl
  rw [Real.log_div hx.ne' hy.ne'] at hm
  have he := Real.sum_range_le_log_div hz.1 hz.2 3
  norm_num [Finset.sum_range_succ] at he
  linarith only [hm,he]

theorem J_bound (x y d z u v r b : ℝ)
    (hd : d = 1 ∨ d = -1) (hy : 0 < y) (hz : z ∈ Ico (0:ℝ) 1)
    (hxy : (1+z)*y ≤ (1-z)*x) (hle : y ≤ x)
    (hu : x ≤ u) (hv : v ≤ y) (hr : y ≤ r)
    (hp : 0 ≤ d*(18/5)+15*(u+r))
    (hb : -(2*723/250)*(z+z^3/3+z^5/5)+(u-v)*(d*(18/5)+15*(u+r)) ≤ b) :
    7*(J (d*y)-J (d*x)) ≤ b := by
  have hl := log_lower hy hz hxy
  have hh : (x-y)*(d*(18/5)+15*(x+y)) ≤ (u-v)*(d*(18/5)+15*(u+r)) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show d*(18/5)+15*(x+y) ≤ d*(18/5)+15*(u+r) by linarith only [hu,hr])
      (sub_nonneg.mpr hle))
    exact mul_le_mul_of_nonneg_right (sub_le_sub hu hv) hp
  have hi : 7*(J (d*y)-J (d*x)) = 723/250*(log y-log x)+(x-y)*(d*(18/5)+15*(x+y)) := by
    rcases hd with rfl|rfl <;> simp only [J,one_mul,neg_one_mul,Real.log_neg_eq_log] <;> ring
  rw [hi]
  linarith only [hl,hh,hb]

theorem integral_minus_bound (hw : Speed w) :
    (∫ t in (0:ℝ)..388/1000, W w t) < 69/10000 + 525/1000*(388/1000) := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨⟨ml,mh⟩,⟨pl,ph⟩⟩ := (box_ends h).1
  obtain ⟨⟨nl,nh⟩,⟨ql,qh⟩⟩ := box_388 h
  have hp : 7*(J (p (level (388/1000)))-J (p (level 0))) ≤ 90535/100000 := by
    simpa only [one_mul] using
      J_bound (p (level 0)) (p (level (388/1000))) 1 (57735/1000000)
        (5724556/10000000) (5099614/10000000) (5099615/10000000) (90535/100000)
        (.inl rfl) (by linarith only [ql]) (by constructor <;> norm_num)
        (by linarith only [pl,qh]) (by linarith only [pl,qh]) ph ql qh
        (by norm_num) (by norm_num)
  have hm : 7*(J (m (level 0))-J (m (level (388/1000)))) ≤ 95857/100000 := by
    simpa only [neg_one_mul,neg_neg] using
      J_bound (-m (level (388/1000))) (-m (level 0)) (-1) (215052/1000000)
        (5823791/10000000) (3762277/10000000) (3762278/10000000) (95857/100000)
        (.inr rfl) (by linarith only [mh]) (by constructor <;> norm_num)
        (by linarith only [nh,ml]) (by linarith only [nh,ml])
        (by linarith only [nl]) (by linarith only [mh]) (by linarith only [ml])
        (by norm_num) (by norm_num)
  apply lt_of_mul_lt_mul_left _ width_pos.le
  rw [integral_W h le_rfl (by norm_num) (by norm_num)]
  unfold primitive
  linarith only [hp,hm,width_bounds.1]

theorem integral_plus_bound (hw : Speed w) :
    (∫ t in (387/1000:ℝ)..1, W w t) < 23/1000 + 525/1000*(1-387/1000) := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨⟨ml,mh⟩,⟨pl,ph⟩⟩ := box_387 h
  obtain ⟨⟨nl,nh⟩,⟨ql,qh⟩⟩ := (box_ends h).2
  have hp : 7*(J (p (level 1))-J (p (level (387/1000)))) ≤ 1842/1000 := by
    simpa only [one_mul] using
      J_bound (p (level (387/1000))) (p (level 1)) 1 (331326/1000000)
        (5101489/10000000) (2562277/10000000) (2562278/10000000) (1842/1000)
        (.inl rfl) (by linarith only [ql]) (by constructor <;> norm_num)
        (by linarith only [pl,qh]) (by linarith only [pl,qh]) ph ql qh
        (by norm_num) (by norm_num)
  have hm : 7*(J (m (level (387/1000)))-J (m (level 1))) ≤ 12102/10000 := by
    simpa only [neg_one_mul,neg_neg] using
      J_bound (-m (level 1)) (-m (level (387/1000))) (-1) (86553/1000000)
        (6924556/10000000) (5821349/10000000) (5821350/10000000) (12102/10000)
        (.inr rfl) (by linarith only [mh]) (by constructor <;> norm_num)
        (by linarith only [nh,ml]) (by linarith only [nh,ml])
        (by linarith only [nl]) (by linarith only [mh]) (by linarith only [ml])
        (by norm_num) (by norm_num)
  apply lt_of_mul_lt_mul_left _ width_pos.le
  rw [integral_W h (by norm_num) le_rfl (by norm_num)]
  unfold primitive
  linarith only [hp,hm,width_bounds.1]

end Cubic
end PeriodicFronts
