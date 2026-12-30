module
public import Solutions.MiddleDichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform margins between the folds and the two sections
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Real Filter Plan
open scoped Topology
set_option autoImplicit false
variable {ε η r δ : ℝ}

theorem band_width : 1 < sHigh-sLow := by
  have hh : √10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < √10 := by positivity
  rw [fold_values.1,fold_values.2.1]
  field_simp
  linarith

theorem door_gaps :
    sLow < R (-(1/10)) ∧ sLow < R jPlus ∧
    R (1/10) < sHigh ∧ R jMinus < sHigh := by
  obtain ⟨m,p,ho,h₁,h₂,h₃,h₄,_⟩ := branch_goal
  have hl := (ho.2.2 sLow (left_mem_Icc.mpr band_order.le)).2.2.1
  have hh := (ho.2.2 sHigh (right_mem_Icc.mpr band_order.le)).1
  have hu : eL < -(1/10) := by linarith [el_bound.2]
  have hv : 1/10 < eR := by linarith [er_bound.1]
  refine ⟨R_middle ⟨le_rfl,by linarith⟩ ⟨hu.le,by linarith⟩ hu,
    hl.symm.trans_lt (R_right h₃.le (h₃.trans h₄).le h₄),
    R_middle ⟨by linarith,hv.le⟩ ⟨by linarith,le_rfl⟩ hv,
    (R_left (h₁.trans h₂).le h₂.le h₁).trans_eq hh⟩

structure DoorSize (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1/200
  left_mid : sLow+5*r ≤ R (-(1/10))
  right_section : sLow+5*r ≤ R jPlus
  right_mid : R (1/10)+5*r ≤ sHigh
  left_section : R jMinus+5*r ≤ sHigh

theorem door_size (hδ : 0 < δ) : ∃ r ∈ Ioo (0:ℝ) δ, DoorSize r := by
  obtain ⟨ha,hb,hc,hd⟩ := door_gaps
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), DoorSize r := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/200),
      Ioo_mem_nhdsGT (show 0 < (R (-(1/10))-sLow)/5 by linarith),
      Ioo_mem_nhdsGT (show 0 < (R jPlus-sLow)/5 by linarith),
      Ioo_mem_nhdsGT (show 0 < (sHigh-R (1/10))/5 by linarith),
      Ioo_mem_nhdsGT (show 0 < (sHigh-R jMinus)/5 by linarith)] with r hr h₁ h₂ h₃ h₄
    exact ⟨hr.1,hr.2,by linarith [h₁.2],by linarith [h₂.2],
      by linarith [h₃.2],by linarith [h₄.2]⟩
  obtain ⟨r,h,h'⟩ := (he.and (Ioo_mem_nhdsGT hδ)).exists
  exact ⟨r,h',h⟩

structure Door (G : ℝ → ℝ) (l j r : ℝ) : Prop where
  fold : l < -(1/10)
  arrival : j ∈ Ioo (0:ℝ) 1
  gap : ∀ z ∈ Icc (-(1/10)) j, G l + 5*r ≤ G z

theorem DoorSize.left (h : DoorSize r) : Door R eL jPlus r := by
  have hl : eL < -(1/10) := by linarith [el_bound.2]
  have hu := field_numbers.2.2.2.2
  refine ⟨hl,⟨outer_signs.2.trans hu.1,hu.2.1⟩,fun z hz => ?_⟩
  rcases le_total z eR with he|he
  · exact h.left_mid.trans (R_middle.monotoneOn ⟨hl.le,hz.1.trans he⟩
      ⟨hl.le.trans hz.1,he⟩ hz.1)
  exact h.right_section.trans (R_right.antitoneOn he hu.1.le hz.2)

theorem DoorSize.right (h : DoorSize r) : Door reverseR (-eR) (-jMinus) r := by
  have hr : 1/10 < eR := by linarith [er_bound.1]
  have hl := field_numbers.2.1
  refine ⟨neg_lt_neg hr,⟨neg_pos.mpr (hl.trans outer_signs.1),by linarith [field_numbers.1]⟩,?_⟩
  intro z hz
  have ha : jMinus ≤ -z := by linarith [hz.2]
  have hb : -z ≤ 1/10 := by linarith [hz.1]
  simp only [reverseR,neg_neg]
  change -sHigh + _ ≤ _
  rcases le_total (-z) eL with he|he
  · linarith only [h.left_section,R_left.antitoneOn hl.le he ha]
  linarith only [h.right_mid,R_middle.monotoneOn ⟨he,hb.trans hr.le⟩
    ⟨he.trans hb,hr.le⟩ hb]

end PeriodicFronts
