module
public import Solutions.EdgeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Retaining more than 73/75 of the exterior dissipation at every peak
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def budget (d : ℝ) := 1 - 2/75 * capLength d

theorem budget_range (hn : Near d) : budget d ∈ Ioo (73/75 : ℝ) 1 := by
  have h := (cap_spec hn).1
  unfold budget
  exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

theorem budget_pos (hn : Near d) : 0 < budget d :=
  lt_trans (by norm_num) (budget_range hn).1

theorem threshold (hp : Recur.Peak d w G) :
    let b := TrialFlow.trial d (G 0) w
    b.Ni^2 + budget d*b.No^2 ≤ 2 * (b.first + b.second + b.third + b.fourth) := by
  have hb := boundary_lower hp.near (hp.occurs.1 0) hp.speed
    (occurs_regular hp.occurs hp.near.low hp.speed 0)
  dsimp only at hb ⊢
  rw [hp.balance,budget]
  linarith only [hb]

theorem necessary (hp : Recur.Peak d w G)
    (hi : let b := TrialFlow.trial d (G 0) w
          2*(b.first+b.second) ≤ a*b.Ni^2)
    (ho : let b := TrialFlow.trial d (G 0) w
          b.third+b.fourth ≤ r*b.Ni*b.No) :
    (1-a)*budget d ≤ r^2 := by
  have ht := threshold hp
  dsimp only at ht hi ho
  apply CutCost.necessary (TraceCost.interior_pos hp) (budget_pos hp.near)
    (y := (TrialFlow.trial d (G 0) w).No)
  linarith only [ht,hi,ho]

end EdgeGain

end PeriodicFronts
