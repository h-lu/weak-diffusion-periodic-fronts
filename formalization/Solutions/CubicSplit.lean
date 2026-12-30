module
public import Solutions.CubicMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two signs of the derivative on the full normalized observation interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

structure Cut (w : ℝ → ℝ) (c : ℝ) : Prop where
  speed : Speed w
  loc : c ∈ Icc (387/1000) (388/1000)
  down : ∀ t ∈ Ioo 0 c, deriv (W w) t ≤ 0
  up : ∀ t ∈ Ioo c 1, 0 ≤ deriv (W w) t

theorem exists_cut (hw : Speed w) : ∃ c, Cut w c := by
  obtain ⟨z,hz,hd,hu⟩ := min_speed hw
  let c := (z-sLow)/width
  have he : level c = z := by unfold c level; field_simp [width_pos.ne']; ring
  have h₀ : 0 < c := by
    apply level_inc.lt_iff_lt.mp
    rw [level_zero,he]
    exact early_mem.1.trans_le hz.1
  have h₁ : c ≤ 1 := by
    apply level_inc.le_iff_le.mp
    rw [level_one,he]
    exact hz.2
  have hd' : ∀ t ∈ Ioo 0 c, deriv (W w) t ≤ 0 := by
    intro t ht
    have hi := level_in (show t ∈ Ioo (0:ℝ) 1 from ⟨ht.1,ht.2.trans_le h₁⟩)
    rw [(W_deriv hw ⟨ht.1,ht.2.trans_le h₁⟩).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hd _ ⟨hi.1,(level_inc ht.2).trans_eq he⟩) width_pos.le
  have hu' : ∀ t ∈ Ioo c 1, 0 ≤ deriv (W w) t := by
    intro t ht
    have hi := level_in (show t ∈ Ioo (0:ℝ) 1 from ⟨h₀.trans ht.1,ht.2⟩)
    rw [(W_deriv hw ⟨h₀.trans ht.1,ht.2⟩).deriv]
    exact mul_nonneg (hu _ ⟨he.symm.trans_lt (level_inc ht.1),hi.2⟩) width_pos.le
  refine ⟨c,hw,⟨le_of_not_gt ?_,le_of_not_gt ?_⟩,hd',hu'⟩
  · exact fun h => (sign_387 hw).not_ge (hu' _ ⟨h,by norm_num⟩)
  exact fun h => (sign_388 hw).not_ge (hd' _ ⟨by norm_num,h⟩)

namespace Cut

variable (h : Cut w c)
include h

theorem in_unit : c ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) h.loc.1,lt_of_le_of_lt h.loc.2 (by norm_num)⟩

theorem mem : c ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self h.in_unit

theorem before : AntitoneOn (W w) (Icc 0 c) := by
  have hi : Icc 0 c ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl h.mem.2
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((W_cont h.speed).mono hi)
  · rw [interior_Icc]
    exact fun t ht => (W_deriv h.speed (Ioo_subset_Ioo le_rfl h.mem.2 ht)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  exact h.down

theorem after : MonotoneOn (W w) (Icc c 1) := by
  have hi : Icc c 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h.mem.1 le_rfl
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((W_cont h.speed).mono hi)
  · rw [interior_Icc]
    exact fun t ht => (W_deriv h.speed (Ioo_subset_Ioo h.mem.1 le_rfl ht)).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  exact h.up

theorem minimum (ht : t ∈ Icc (0:ℝ) 1) : W w c ≤ W w t := by
  rcases le_total t c with ht'|ht'
  · exact h.before ⟨ht.1,ht'⟩ ⟨h.mem.1,le_rfl⟩ ht'
  exact h.after ⟨le_rfl,h.mem.2⟩ ⟨ht',ht.2⟩ ht'

theorem positive : 525/1000 < W w c := W_middle h.speed h.loc

theorem deriv_int : IntegrableOn (deriv (W w)) (Icc (0:ℝ) 1) := by
  have ha : MonotoneOn (fun x => -W w x) (uIcc 0 c) := by
    rw [uIcc_of_le h.mem.1]
    exact h.before.neg
  have hb : MonotoneOn (W w) (uIcc c 1) := by
    rw [uIcc_of_le h.mem.2]
    exact h.after
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
  have hd : IntervalIntegrable (deriv (W w)) volume 0 c := by
    have he : (fun t => -deriv (fun x => -W w x) t) = deriv (W w) := by
      ext t
      simp only [deriv.fun_neg,neg_neg]
    rw [← he]
    exact ha.intervalIntegrable_deriv.neg
  exact hd.trans hb.intervalIntegrable_deriv

end Cut

def nMinus (w : ℝ → ℝ) (t : ℝ) := max (-deriv (W w) t) 0
def nPlus (w : ℝ → ℝ) (t : ℝ) := max (deriv (W w) t) 0

theorem nMinus_nonneg (w : ℝ → ℝ) (t : ℝ) : 0 ≤ nMinus w t := le_max_right _ _
theorem nPlus_nonneg (w : ℝ → ℝ) (t : ℝ) : 0 ≤ nPlus w t := le_max_right _ _

theorem split_deriv (w : ℝ → ℝ) (t : ℝ) : deriv (W w) t = nPlus w t - nMinus w t := by
  unfold nPlus nMinus
  rcases le_total 0 (deriv (W w) t) with hn|hn
  · rw [max_eq_left hn,max_eq_right (neg_nonpos.mpr hn),sub_zero]
  rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_sub,neg_neg]

theorem plus_int (hw : Speed w) : IntegrableOn (nPlus w) (Icc (0:ℝ) 1) := by
  obtain ⟨c,h⟩ := exists_cut hw
  exact h.deriv_int.pos_part

theorem minus_int (hw : Speed w) : IntegrableOn (nMinus w) (Icc (0:ℝ) 1) := by
  obtain ⟨c,h⟩ := exists_cut hw
  exact h.deriv_int.neg.pos_part

end Cubic
end PeriodicFronts
