module
public import Solutions.ResponseIntegrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The third entropy contribution with the two endpoint pressures
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (h : Family d f w H X C)
include hn hf hw h

theorem oriented (hp : 0 < p) (hq : 0 < q) (hl : l ∈ Ioc (0:ℝ) 1)
    (hwid : ∀ t ∈ uIcc p q, l ≤ widthEnd d f w t)
    (hu : u ≤ min p q * reach f) (hv : r ≤ max p q * reach f) (hs : Panel H X C u r m v 1) :
    |∫ t in p..q, (TrialFlow.trial d f w).primitive t 1| ≤
      |q-p| * moment l m v*(TrialFlow.trial d f w).Ni := by
  have hj := integrated hn hf hw h (lt_min hp hq)
    (min_le_max : min p q ≤ max p q) hl hwid hu hv hs
  rcases le_total p q with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    simpa only [min_eq_left he,max_eq_right he] using hj
  rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
  simpa only [min_eq_right he,max_eq_left he] using hj

theorem third (hl : l ∈ Ioc (0:ℝ) 1)
    (hwid : ∀ t ∈ uIcc (center d f w) (TrialFlow.project d f w), l ≤ widthEnd d f w t)
    (hu : u ≤ min (center d f w) (TrialFlow.project d f w) * reach f)
    (hv : r ≤ max (center d f w) (TrialFlow.project d f w) * reach f)
    (hs : Panel H X C u r m v 1) :
    |(TrialFlow.trial d f w).third| ≤ moment l m v *
        |TrialFlow.project d f w - center d f w| * (TrialFlow.trial d f w).Ni := by
  rw [mul_comm (moment _ _ _)]
  exact oriented hn hf hw h (center_pos hn hf hw) (project_pos hf hw) hl hwid hu hv hs

end ResponseChord

end PeriodicFronts
