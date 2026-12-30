module
public import Solutions.EndCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Both cut values compared at the same pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def price (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  min (mass f w (test d p) (capLength d)) (gap d)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem upper_price (hg : gap d ≤ 1/2) (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    mass f w (test d p) ((TrialFlow.trial d f w).W y p) ≤
      EndGap.price d f w p + mass f w (test d p) (1-y) := by
  have ht := test_pos hn hp
  have hy' := ext_level hf hy
  obtain ⟨hu,_,hv⟩ := W_bounds hn hf hw hp hy
  have hu' := short_strip (show (TrialFlow.trial d f w).W y p ∈ Icc (0:ℝ) 1 from
    ⟨hu.le,hv.trans (cap_mem hn).2⟩)
  have he := (mass_inc hf hw ht).monotoneOn hu' (short_strip (cap_mem hn)) hv
  have hm := (trial_bound hf hw ht le_rfl hy').1
  rw [EndGap.price]
  rcases test_cases hn hf hw hg hp with h|h
  · rw [h,priced hn hf hw hp hy]
    rw [h] at hm
    have ha : 0 ≤ actualMass f (1-y) := by
      obtain ⟨a,_,ha,_,hh⟩ := bracket hf hw
      exact (tail_bound hf hw ha (fun _ hx => (hh _ hx).1) hy').1
    rcases le_total (mass f w p (capLength d)) (gap d) with hl|hl
    · rw [min_eq_left hl]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hm)
    rw [min_eq_right hl]
    exact (min_le_right _ _).trans (by linarith only [ha])
  rw [min_eq_left h]
  exact he.trans (le_add_of_nonneg_right hm)

theorem lower_price (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    EndGap.price d f w p - actualMass f (1-y) ≤
      mass f w (test d p) ((TrialFlow.trial d f w).W y p) := by
  have ht := test_pos hn hp
  have hy' := ext_level hf hy
  have hm := (trial_bound hf hw hp le_rfl hy').1
  have ha : 0 ≤ actualMass f (1-y) := by
    obtain ⟨a,_,ha,_,hh⟩ := bracket hf hw
    exact (tail_bound hf hw ha (fun _ hx => (hh _ hx).1) hy').1
  rw [EndGap.price,W_eq]
  rcases le_total (capLength d) (TrialFlow.raw d f w y p) with h|h
  · rw [min_eq_left h]
    exact (sub_le_self _ ha).trans (min_le_left _ _)
  rw [min_eq_right h]
  have hr := raw_closed hn hf hw hp hy
  refine le_trans ?_ ((mass_anti hf hw hr.1).antitoneOn ht hp (test_le d p))
  change _ ≤ mass f w p (TrialFlow.raw d f w y p)
  rw [hr.2]
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans (le_add_of_nonneg_left hm)

end EndGap

end PeriodicFronts
