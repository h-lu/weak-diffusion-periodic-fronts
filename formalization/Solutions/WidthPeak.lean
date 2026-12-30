module
public import Solutions.WidthUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary comparison at a peak for any bound on the first three terms
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Radial Moving TraceCost

def uniform (d : ℝ) := √(capLength d*(113+119*capLength d)/8)

theorem fourth (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    let b := TrialFlow.trial d (G t) w
    |b.fourth| ≤ ceiling (G t)*uniform d*b.Ni*b.No := by
  have hf := ho.1 t
  have hi := fourth_abs hn hf hw (occurs_regular ho hn.low hw t)
  have hu : tailNorm d (G t) w ≤ uniform d :=
    le_sqrt_of_sq_le (by linarith only [tail_square hn hw ho t])
  exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (ceiling_nonneg _)) (Ni_nonneg _ _ _)) (No_nonneg _ _ _))

theorem necessary (hp : Recur.Peak d w G)
    (h : let b := TrialFlow.trial d (G 0) w
         2*(b.first+b.second+b.third) ≤ a*b.Ni^2 + 2*k*b.Ni*b.No)
    (ht : tailNorm d (G 0) w ≤ t) :
    (1-a)*EdgeGain.budget d ≤ (k+ceiling (G 0)*t)^2 := by
  let b := TrialFlow.trial d (G 0) w
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  have hh := (le_abs_self b.fourth).trans (fourth_abs hp.near (hp.occurs.1 0) hp.speed hr)
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (ceiling_nonneg (G 0))) (Ni_nonneg d (G 0) w))
    (No_nonneg d (G 0) w)
  apply CutCost.necessary (interior_pos hp) (EdgeGain.budget_pos hp.near) (y := b.No)
  have he := EdgeGain.threshold hp
  dsimp only [b] at h hh he ⊢
  linarith only [hh.trans hi,h,he]

theorem necessary_uniform (hp : Recur.Peak d w G)
    (h : let b := TrialFlow.trial d (G 0) w
         2*(b.first+b.second+b.third) ≤ a*b.Ni^2 + 2*k*b.Ni*b.No) :
    (1-a)*EdgeGain.budget d ≤ (k+ceiling (G 0)*uniform d)^2 :=
  necessary hp h (le_sqrt_of_sq_le (by
    linarith only [tail_square hp.near hp.speed hp.occurs 0]))

end WidthBound

end PeriodicFronts
