module
public import Solutions.CutCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Differences of clipped responses with independent upper and lower estimates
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

variable {F : ℝ → ℝ}

theorem portion_upper (hl : 0 < l) (h : l ≤ u) (hy : y ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (hb : ∀ x ∈ levels, F x ≤ b) :
    applyCut l F y - applyCut u F y ≤ (portion l y - portion u y) * b := by
  have hu : ContinuousOn (fun x => cutWeight l x - cutWeight u x) (Icc (0:ℝ) 1) :=
    (cutWeight_cont l).continuousOn.sub (cutWeight_cont u).continuousOn
  have he := weighted_upper hu hF le_rfl hy.2 hy.1
    (fun _ hx => sub_nonneg.mpr (cut_anti hx.2.le hl h)) hb
  simp only [sub_mul] at he
  rw [intervalIntegral.integral_sub (on_interval (continuous_cut l hF) le_rfl hy.2 hy.1)
    (on_interval (continuous_cut u hF) le_rfl hy.2 hy.1),
    intervalIntegral.integral_sub ((cutWeight_cont l).intervalIntegrable _ _)
      ((cutWeight_cont u).intervalIntegrable _ _)] at he
  exact he

theorem cut_difference (hl : 0 < l) (hu : 0 < u) (hy : y ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn F (Icc (0:ℝ) 1))
    (ha : ∀ x ∈ levels, F x ≤ a) (hb : ∀ x ∈ levels, -F x ≤ b) :
    applyCut l F 1 - applyCut u F y ≤ gain l u y * a + loss l u y * b := by
  have ht := tail_upper hl hy hF ha
  rcases le_total l u with h|h
  · rw [loss_small hl hy h,gain,max_eq_left (sub_nonneg.mpr (portion_anti hy hl h))]
    linarith only [ht,portion_upper hl h hy hF ha]
  have hh := portion_upper hu h hy (F := fun x => -F x) hF.neg hb
  rw [apply_neg,apply_neg] at hh
  rw [loss,gain,max_eq_right (sub_nonpos.mpr (portion_anti hy hu h)),
    max_eq_left (sub_nonneg.mpr (portion_anti hy hu h))]
  linarith only [ht,hh]

theorem cut_difference_abs (hl : 0 < l) (hu : 0 < u) (hy : y ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (h : ∀ x ∈ levels, |F x| ≤ C) :
    |applyCut l F 1 - applyCut u F y| ≤ (gain l u y + loss l u y) * C := by
  have ha : ∀ x ∈ levels, F x ≤ C := fun _ hx => (abs_le.mp (h _ hx)).2
  have hb : ∀ x ∈ levels, -F x ≤ C := fun _ hx => neg_le.mpr (abs_le.mp (h _ hx)).1
  rw [add_mul]
  refine abs_le.mpr ⟨?_,cut_difference hl hu hy hF ha hb⟩
  have hi := cut_difference hl hu hy (F := fun x => -F x) hF.neg hb
    (b := C) (fun _ hx => by rw [neg_neg]; exact ha _ hx)
  rw [apply_neg,apply_neg] at hi
  linarith only [hi]

theorem difference_envelope (hl : l ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (ht : 1-y ≤ u) (hF : ContinuousOn F (Icc (0:ℝ) 1))
    (h : ∀ x ∈ levels, |F x| ≤ C) :
    |applyCut l F 1 - applyCut u F y| ≤ (|u-l|+(1-y)^2/u)/2 * C :=
  (cut_difference_abs hl.1 hu.1 hy hF h).trans
    (mul_le_mul_of_nonneg_right (mass_difference hl hu hy ht)
      ((abs_nonneg _).trans (h _ zero_level)))

end CutCost

end PeriodicFronts
