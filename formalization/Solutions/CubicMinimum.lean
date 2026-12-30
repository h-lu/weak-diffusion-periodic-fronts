module
public import Solutions.CubicBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint speeds and the location of the change of derivative sign
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

theorem W_bounds {l u v r : ℝ} (h : Outer m p) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u < 0) (hv : 0 < v) (hl : l ≤ m (level t)) (hu' : m (level t) ≤ u)
    (hv' : v ≤ p (level t)) (hr : p (level t) ≤ r) :
    W (speedSum m p) t ∈ Icc (1/(-(7*l)) + 1/(7*r)) (1/(-(7*u)) + 1/(7*v)) := by
  obtain ⟨hm,hp⟩ := h.signs (level_mem ht)
  rw [W,speedSum,abs_of_neg hm]
  unfold F at *
  exact ⟨add_le_add (one_div_le_one_div_of_le (neg_pos.mpr hm) (by linarith))
    (one_div_le_one_div_of_le hp (by linarith)),
    add_le_add (one_div_le_one_div_of_le (by linarith) (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))⟩

theorem W_ends (hw : Speed w) :
    W w 0 ∈ Ioo (629/1000) (630/1000) ∧ W w 1 ∈ Ioo (763/1000) (764/1000) := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨⟨⟨l₀,u₀⟩,⟨v₀,r₀⟩⟩,⟨⟨l₁,u₁⟩,⟨v₁,r₁⟩⟩⟩ := box_ends h
  have hl := W_bounds h ⟨le_rfl,zero_le_one⟩ (by norm_num) (by norm_num) l₀ u₀ v₀ r₀
  have hr := W_bounds h ⟨zero_le_one,le_rfl⟩ (by norm_num) (by norm_num) l₁ u₁ v₁ r₁
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hl.1,lt_of_le_of_lt hl.2 (by norm_num)⟩,
         ⟨lt_of_lt_of_le (by norm_num) hr.1,lt_of_le_of_lt hr.2 (by norm_num)⟩⟩

theorem W_middle (hw : Speed w) (ht : t ∈ Icc (387/1000:ℝ) (388/1000)) :
    525/1000 < W w t := by
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  have ha : (387/1000:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hb : (388/1000:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hi : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  obtain ⟨hm,hp⟩ := h.monotone
  have ma := hm.antitoneOn (level_mem ha) (level_mem hi) (level_inc.monotone ht.1)
  have mb := hm.antitoneOn (level_mem hi) (level_mem hb) (level_inc.monotone ht.2)
  have pa := hp.antitoneOn (level_mem ha) (level_mem hi) (level_inc.monotone ht.1)
  have pb := hp.antitoneOn (level_mem hi) (level_mem hb) (level_inc.monotone ht.2)
  obtain ⟨⟨_,u⟩,⟨_,r⟩⟩ := box_387 h
  obtain ⟨⟨l,_⟩,⟨v,_⟩⟩ := box_388 h
  have hl := W_bounds h hi (by norm_num) (by norm_num)
    (l.trans mb) (ma.trans u) (v.trans pb) (pa.trans r)
  exact lt_of_lt_of_le (by norm_num) hl.1

theorem sign_387 (hw : Speed w) : deriv (W w) (387/1000) < 0 := by
  have hi : (387/1000:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [(W_deriv hw hi).deriv]
  apply mul_neg_of_neg_of_pos _ width_pos
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨hl,_⟩ := outer_strict h (level_in hi)
  obtain ⟨⟨l,_⟩,⟨v,_⟩⟩ := box_387 h
  have hd := (den_left hl l).trans_lt
    (lt_of_lt_of_le (show weightDen (-5821350/10000000) < weightDen (5101488/10000000)
      by norm_num [weightDen,dropR]) (den_right (by unfold eR; linarith [inv_root.2]) v))
  rw [(speed_deriv h (level_in hi)).deriv,sub_neg]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (den_pos (.inl hl)))
    (mul_lt_mul_of_pos_left hd (by norm_num))

theorem sign_388 (hw : Speed w) : 0 < deriv (W w) (388/1000) := by
  have hi : (388/1000:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [(W_deriv hw hi).deriv]
  apply mul_pos _ width_pos
  obtain ⟨⟨m,p,h,rfl⟩,_⟩ := hw
  obtain ⟨_,hr⟩ := outer_strict h (level_in hi)
  obtain ⟨⟨_,u⟩,⟨_,r⟩⟩ := box_388 h
  have hd := (den_right hr r).trans_lt
    (lt_of_lt_of_le (show weightDen (5099615/10000000) < weightDen (-5823790/10000000)
      by norm_num [weightDen,dropR]) (den_left (by unfold eL; linarith [inv_root.2]) u))
  rw [(speed_deriv h (level_in hi)).deriv,sub_pos]
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (den_pos (.inr hr)))
    (mul_lt_mul_of_pos_left hd (by norm_num))

end Cubic
end PeriodicFronts
