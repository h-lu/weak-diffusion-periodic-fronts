module
public import Solutions.CutSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Closed formulas at the inner interface and a bound at both width extremes
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem interface_left (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels) (h : l ≤ 1-z) :
    gain l (1-z) z = 1-z-l/2 ∧ loss l (1-z) z = 0 := by
  have hr := sub_pos.mpr hz.2
  have hu : 1-z ∈ Ioc (0:ℝ) 1 := ⟨hr,sub_le_self _ hz.1⟩
  refine ⟨?_,loss_small hl.1 (Ico_subset_Icc_self hz) h⟩
  rw [gain_small hl hu (Ico_subset_Icc_self hz) le_rfl h]
  field_simp
  ring

theorem interface_right (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels) (h : 1-z ≤ l) :
    gain l (1-z) z = (1-z)^2/(2*l) ∧ loss l (1-z) z = (l-(1-z))^2/(2*l) := by
  have hr := sub_pos.mpr hz.2
  have hu : 1-z ∈ Ioc (0:ℝ) 1 := ⟨hr,sub_le_self _ hz.1⟩
  have hp := hl.1
  refine ⟨gain_large hr (Ico_subset_Icc_self hz) le_rfl h,?_⟩
  rw [loss_large hl hu (Ico_subset_Icc_self hz) le_rfl h]
  field_simp
  ring

theorem interface_side (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels)
    (h : 1-z ≤ l) : gain l (1-z) z + loss l (1-z) z ≤ l/2 := by
  have he := interface_right hl hz h
  rw [he.1,he.2,← add_div,div_le_iff₀ (by have := hl.1; positivity)]
  linarith only [mul_nonneg (sub_pos.mpr hz.2).le (sub_nonneg.mpr h)]

theorem interface_bound (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels) (hu : l ≤ ρ) :
    gain l (1-z) z + loss l (1-z) z ≤ max (1-z) (ρ/2) := by
  rcases le_total l (1-z) with h|h
  · rw [(interface_left hl hz h).1,(interface_left hl hz h).2,add_zero]
    exact (sub_le_self _ (half_pos hl.1).le).trans (le_max_left _ _)
  exact (interface_side hl hz h).trans
    ((div_le_div_of_nonneg_right hu (by norm_num)).trans (le_max_right _ _))

theorem W_short (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p)
    (hy : y ∈ Icc (f.z sLow) 1) : (TrialFlow.trial d f w).W y p ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨ha,_,hb⟩ := W_bounds hn hf hw hp hy
  exact ⟨ha,hb.trans (cap_spec hn).1.2.le⟩

theorem W_edge (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hp : 0 < p) :
    (TrialFlow.trial d f w).W (f.z sLow) p = 1-f.z sLow := by
  rw [← opt_outer d f w p le_rfl]
  exact opt_inner hn hf hw hp le_rfl

end CutCost

end PeriodicFronts
