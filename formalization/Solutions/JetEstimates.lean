module
public import Solutions.StrongDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing estimates on the density to the exact metric of X
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real
open scoped Topology
set_option autoImplicit false
variable {d C h : ℝ} {n : ℕ}

def jetEntry (x : X d) (n : ℕ) := if n = 1 then dxX x else dxxX x

theorem jetEntry_mem (x : X d) (n : ℕ) : MemLp (jetEntry x n) 2 volume := by
  unfold jetEntry
  split
  · exact (dxX_slide x).mem
  exact (dxxX_slide x).mem

theorem diffSize_initial (x : X d) (hh : 0 < h) (hn : n = 1 ∨ n = 2) :
    diffSize h n (base x) ≤ size₂ (jetEntry x n) * h^n := by
  rcases hn with rfl | rfl
  · rw [pow_one]
    exact ((dxX_slide x).inc_bound hh).2
  exact ((dxX_slide x).double_bound (dxxX_slide x) hh).2

theorem diffN_translation (x : X d) (hh : 0 < h) (hn : n = 1 ∨ n = 2) (z : ℝ) :
    Bound₂ (fun y => diffN h n (density (base x)) (y-z) - diffN h n (density (base x)) y)
      (translationGap (jetEntry x n) z * h^n) := by
  have hi := ((dxX_slide x).shift z).sub (dxX_slide x)
  have hj := ((dxxX_slide x).shift z).sub (dxxX_slide x)
  rcases hn with rfl | rfl
  · have he := hi.inc_bound hh
    rw [← diffN_one, diffN_sub] at he
    rw [pow_one]
    refine he.congr (Eventually.of_forall fun y => ?_)
    simp only [diffN_one, inc, add_sub_right_comm y h z]
  have he := hi.double_bound hj hh
  rw [diffN_sub] at he
  refine he.congr (Eventually.of_forall fun y => ?_)
  simp only [diffN_two,inc,add_sub_right_comm _ h z]

theorem jet_zero_estimate (x y : X d) :
    dist (jet x).fst (jet y).fst ≤ √(dist (base x) (base y)) := by
  unfold jet
  rw [l2_dist_version x.property.1 y.property.1]
  simp only [sub_sub_sub_cancel_right]
  exact (density_difference₂ (base x) (base y)).2

theorem jet_entry_dist (x y : X d) (n : ℕ) :
    size₂ (fun z => jetEntry x n z - jetEntry y n z) =
      if n = 1 then dist (jet x).snd.fst (jet y).snd.fst
        else dist (jet x).snd.snd (jet y).snd.snd := by
  unfold jetEntry
  split
  · simp only [dxX,add_sub_add_right_eq_sub]
    exact (l2_dist_version (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)).symm
  simp only [dxxX,add_sub_add_right_eq_sub]
  exact (l2_dist_version (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)).symm

theorem jet_entry_estimate (x y : X d) (hn : n = 1 ∨ n = 2)
    (he : ∀ h : ℝ, 0 < h → Bound₂ (diffN h n (deltaN x y)) (C*h^n)) :
    size₂ (fun z => jetEntry x n z - jetEntry y n z) ≤ C := by
  have hi := (dxX_slide x).sub (dxX_slide y)
  have hj := (dxxX_slide x).sub (dxxX_slide y)
  rcases hn with rfl | rfl
  · exact hi.strong.le he
  exact (hi.strong_two hj).le he

theorem jet_dist_le (x y : X d) :
    dist (jet x) (jet y) ≤ dist (jet x).fst (jet y).fst +
      dist (jet x).snd.fst (jet y).snd.fst + dist (jet x).snd.snd (jet y).snd.snd := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [jet_dist_sq]
  nlinarith [dist_nonneg (x := (jet x).fst) (y := (jet y).fst),
    dist_nonneg (x := (jet x).snd.fst) (y := (jet y).snd.fst),
    dist_nonneg (x := (jet x).snd.snd) (y := (jet y).snd.snd)]

theorem regular_dist_estimate (x y : X d)
    (he : ∀ n : ℕ, n = 1 ∨ n = 2 → ∀ h : ℝ, 0 < h →
      Bound₂ (diffN h n (deltaN x y)) (C*h^n)) :
    dist x y ≤ dist (base x) (base y) + √(dist (base x) (base y)) + 2*C := by
  have h₁ := jet_entry_estimate x y (.inl rfl) (he 1 (.inl rfl))
  have h₂ := jet_entry_estimate x y (.inr rfl) (he 2 (.inr rfl))
  norm_num [jet_entry_dist] at h₁ h₂
  rw [dist_regular]
  linarith [jet_dist_le x y,jet_zero_estimate x y]

end PeriodicFronts
