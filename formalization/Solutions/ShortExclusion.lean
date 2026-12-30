module
public import Solutions.ShortObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Excluding every positive entropy peak with crossing at most one tenth
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow TraceCost CutCost Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem exclude (h : Recur.Peak d w G) (hz : (G 0).z sLow ≤ 1/10) : False := by
  have hn := h.near
  have hf := h.occurs.1 0
  have hg := gap_floor hn hf hz
  have hj := jump h (by norm_num : (0:ℝ) ≤ 8/3) (by linarith only [hg])
  have he := obstruction h (by linarith only [hz]) (by norm_num) hj
    (tail hn h.speed h.occurs 0 hg) (short_ceiling hn hf hz) (short_distance hf hz)
  linarith only [he,(EdgeGain.budget_range hn).1]

theorem crossing (h : Recur.Peak d w G) : 1/10 < (G 0).z sLow :=
  lt_of_not_ge (exclude h)

theorem reduce_to_remaining
    (h : ∀ d w (G : ℝ → Shape), gap d ∈ Ioc EndGap.gapCut (5/3) →
      distance ((G 0).z sLow) < EndGap.cutoff → 1/10 < (G 0).z sLow → ¬Recur.Peak d w G) :
    Classification ∧ Stability :=
  EndGap.reduce_to_remaining fun _ _ _ hg hx hp => h _ _ _ hg hx (crossing hp) hp

end ShortCrossing

end PeriodicFronts
