module
public import Solutions.CutWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive and negative masses of the difference of two truncated weights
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

def gain (l u y : ℝ) := tail l (1-y) + max (portion l y - portion u y) 0
def loss (l u y : ℝ) := max (portion u y - portion l y) 0

theorem portion_anti (hy : y ∈ Icc (0:ℝ) 1) (hl : 0 < l) (h : l ≤ u) :
    portion u y ≤ portion l y := by
  refine intervalIntegral.integral_mono_on hy.1 ((cutWeight_cont _).intervalIntegrable _ _)
    ((cutWeight_cont _).intervalIntegrable _ _) ?_
  exact fun _ hx => cut_anti (hx.2.trans hy.2) hl h

theorem gain_nonneg (hl : 0 < l) (hy : y ≤ 1) (u : ℝ) : 0 ≤ gain l u y :=
  add_nonneg (tail_nonneg hl (sub_nonneg.mpr hy)) (le_max_right _ _)

theorem loss_nonneg (l u y : ℝ) : 0 ≤ loss l u y := le_max_right _ _

theorem gain_small (hl : l ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (ht : 1-y ≤ u) (h : l ≤ u) :
    gain l u y = (u-l)/2 + (1-y)^2/(2*u) := by
  rw [gain,max_eq_left (sub_nonneg.mpr (portion_anti hy hl.1 h)),
    portion_eq hl hy.2,portion_eq hu hy.2,tail_quadratic ht]
  ring

theorem loss_small (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) (h : l ≤ u) :
    loss l u y = 0 := max_eq_right (sub_nonpos.mpr (portion_anti hy hl h))

theorem gain_large (hu : 0 < u) (hy : y ∈ Icc (0:ℝ) 1) (ht : 1-y ≤ u) (h : u ≤ l) :
    gain l u y = (1-y)^2/(2*l) := by
  rw [gain,max_eq_right (sub_nonpos.mpr (portion_anti hy hu h)),add_zero,
    tail_quadratic (ht.trans h)]

theorem loss_large (hl : l ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (ht : 1-y ≤ u) (h : u ≤ l) :
    loss l u y = (l-u)/2 + (1-y)^2/(2*l) - (1-y)^2/(2*u) := by
  rw [loss,max_eq_left (sub_nonneg.mpr (portion_anti hy hu.1 h)),
    portion_eq hl hy.2,portion_eq hu hy.2,tail_quadratic ht,tail_quadratic (ht.trans h)]
  ring

theorem mass_difference (hl : l ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (ht : 1-y ≤ u) :
    gain l u y + loss l u y ≤ (|u-l|+(1-y)^2/u)/2 := by
  rcases le_total l u with h|h
  · rw [gain_small hl hu hy ht h,loss_small hl.1 hy h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_of_eq (by ring)
  rw [gain_large hu.1 hy ht h,loss_large hl hu hy ht h,abs_of_nonpos (sub_nonpos.mpr h)]
  have hh := div_le_div_of_nonneg_left (sq_nonneg (1-y)) hu.1 h
  rw [show (1-y)^2/(2*l) = (1-y)^2/l/2 by ring,
    show (1-y)^2/(2*u) = (1-y)^2/u/2 by ring]
  linarith only [hh]

end CutCost

end PeriodicFronts
