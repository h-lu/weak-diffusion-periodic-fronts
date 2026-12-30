module
public import Solutions.TrialAfterTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Splitting the observed part at the edge of a fixed width
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem ico_split {F : ℝ → ℝ} (ha : a ≤ c) (hb : c ≤ b) (hi : IntegrableOn F (Ico a b)) :
    (∫ x in Ico a b, F x) = (∫ x in Ico a c, F x) + ∫ x in Ico c b, F x := by
  rw [← Ico_union_Ico_eq_Ico ha hb,setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
    (hi.mono_set (Ico_subset_Ico_right hb)) (hi.mono_set (Ico_subset_Ico_left ha))]

theorem prior_diff {F : ℝ → ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hi : IntegrableOn F (Ico 0 b)) :
    (∫ x in Ico a b, F x) = Green.prior F b - Green.prior F a := by
  rw [Green.prior,Green.prior,ico_split ha hb hi,add_sub_cancel_left]

theorem cut_after {U : ℝ → ℝ} (hl : 0 < l) (hy : 1-l ≤ y) :
    (∫ x in Ico y 1, cut U l x) = Green.after U y / l := by
  rw [Green.after,← integral_div]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx => by
    rw [cut,cut_right hl (hy.trans hx.1),div_mul_eq_mul_div]

theorem cut_before {U : ℝ → ℝ} (hl : 0 < l) (hy : y ≤ 1-l) :
    (∫ x in Ico a y, cut U l x) = ∫ x in Ico a y, U x :=
  setIntegral_congr_fun measurableSet_Ico fun _ hx => by
    rw [cut,cut_left hl (hx.2.le.trans hy),one_mul]

theorem split_mem (hy : y ∈ levels) (hl : 0 < l) : max y (1-l) ∈ levels :=
  ⟨hy.1.trans (le_max_left _ _),max_lt hy.2 (sub_lt_self _ hl)⟩

theorem actualPart_eq (hf : f.Valid d) (hy : y ∈ levels) (hl : 0 < l) :
    actualPart f l y =
      Green.prior (low f) (max y (1-l)) - Green.prior (low f) y +
        Green.after (low f) (max y (1-l)) / l := by
  have hm := split_mem hy hl
  rw [actualPart,ico_split (le_max_left y (1-l)) hm.2.le
    ((cut_actual_int hf hl).mono_set (Ico_subset_Ico_left hy.1)),
    cut_after hl (le_max_right _ _),← prior_diff hy.1 (le_max_left _ _) (low_short hf hm)]
  rcases le_total y (1-l) with he|he
  · rw [max_eq_right he,cut_before hl le_rfl]
  simp [max_eq_left he]

end TrialFlow

end PeriodicFronts
