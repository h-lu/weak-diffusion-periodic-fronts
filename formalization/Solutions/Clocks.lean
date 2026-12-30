module
public import Solutions.PassUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Paired physical passage times, Lemma 8.2
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

open Passage

namespace Passage
variable {d k K ε η i a b c e j o : ℝ} {P Q : Leg d} {W V : Window} {f : ℝ → ℝ}

theorem clock_bounds (hr : Ready d W k K ε η) (hs : Ready d V k K ε η)
    (hp : P.On W ε η i) (hq : Q.On V ε η i)
    (h : Pair (k/2) η (arc i P) (arc i Q) a b c e j o f)
    (he : Conditions (k/2) (levelC k K) η (root η)) :
    ClockBounds P Q η (clockC (k/2) (levelC k K) (viewC k K)) a e f := by
  have hi := side_of_on hp
  have h₁ := hr.frame hp
  have h₂ := hs.frame hq
  have hv := (h₁.read a).data
  have hc := clockC_bounds h.fst.pos (levelC_pos hv.pos hv.M_pos) (viewC_pos hv.pos hv.M_pos)
  obtain ⟨hfin,hbdd⟩ := physical_size h₁ h₂ f
  refine ⟨hfin,hbdd,fun M hm => ?_⟩
  have hh := (physical_comparison hr hs hp hq h hm).estimate he
  have hn := hh.budget_nn
  rw [physical_budget hi] at hn
  have hη := h.fst.relax
  refine ⟨(physical_exit hi hh.toLand).trans ?_,fun t ht ht' =>
    ⟨(hh.dpos ht ht').1,(physical_rate h₁ h₂ hi hh hm ht ht').trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2.1 hη.le) hn
  · exact mul_le_mul_of_nonneg_right hc.2.2.1 hn
  have hu := Estimate.physical_next hi hh
  rw [root_sq hη] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2.2.2
    (Real.rpow_pos_of_pos hη _).le) hn)

end Passage

/-- The clock estimate is uniform for independent windows and arbitrary bounds
on the shape difference along the matched passage. -/
theorem clocks_goal : Plan.ClocksGoal := by
  intro d hs W V
  obtain ⟨k,K,hk,_,hK,hr⟩ := ready_both hs W V
  have hc := clockC_bounds (half_pos hk) (levelC_pos hk hK) (viewC_pos hk hK)
  refine ⟨_,hc.1,small_iff.mpr ?_⟩
  filter_upwards [hr.ev,(route_ev (half_pos hk)).ev,(conditions_ev (half_pos hk)
    (levelC k K)).ev] with p he hu hl i P Q hp hq
  have hi := side_of_on hp
  obtain ⟨a,b,c,h⟩ := hu _ (he.1.run hp)
  obtain ⟨e,j,o,h'⟩ := hu _ (he.2.run hq)
  obtain ⟨f,hf⟩ := sync h h'
  exact ⟨a,e,f,(he.1.frame hp).landing hi h,(he.2.frame hq).landing hi h',
    hf.matched hi,clock_bounds he.1 he.2 hp hq ⟨hf,h,h'⟩ hl⟩

end PeriodicFronts
