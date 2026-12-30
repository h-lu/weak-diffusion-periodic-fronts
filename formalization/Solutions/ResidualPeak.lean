module
public import Solutions.ResidualThird
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Interior and primitive tests at a positive peak
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Residual
open TrialFlow Stationary TraceCost MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D : MeanTrace.Weight} {F : ℝ → ℝ}

open CutCost
variable {J : ℝ}

def Bill (d : ℝ) (f : Shape) (w : ℝ → ℝ) (C : ℝ) :=
  let p := min (center d f w) (TrialFlow.project d f w)
  let q := max (center d f w) (TrialFlow.project d f w)
  Cell (piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni) 0 1 C

theorem charge (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hc : Bill d f w C)
    (hC : 0 ≤ C) (hj : |TrialFlow.project d f w - center d f w| ≤
      k * (TrialFlow.trial d f w).No) :
    (TrialFlow.trial d f w).third ≤ C*k*(TrialFlow.trial d f w).Ni*(TrialFlow.trial d f w).No := by
  refine (le_abs_self _).trans ((oriented hn hf hw (center_pos hn hf hw)
    (project_pos hf hw) hc).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj
    (Ni_nonneg d f w)) hC).trans_eq (by ring)

theorem obstruction (hp : Recur.Peak d w G) (hj : ObservedCut.Global d (G 0) w J)
    (hC : 0 ≤ C) (hD : D.Fits ((G 0).z sLow) C)
    (he : MeanTrace.Edge d (G 0) w D D 0)
    (hx : Cell (excess d (G 0) w D) ((G 0).z sLow)
      ((TrialFlow.trial d (G 0) w).Ni^2) 0 r s)
    (hz : (G 0).z sLow ≤ r)
    (h : let b := TrialFlow.trial d (G 0) w
         b.third ≤ k*b.Ni*b.No)
    (ht : tailNorm d (G 0) w ≤ t) :
    (1-2*(C+s))*EdgeGain.budget d ≤ (k+J*t)^2 := by
  have hi := recover (hp.occurs.1 0) hp.speed
    (occurs_regular hp.occurs hp.near.low hp.speed 0) hC hD he (hx.full hz)
  refine ObservedCut.necessary hp hj ?_ ht
  dsimp only at hi h ⊢
  linarith only [hi,h]

end Residual

end PeriodicFronts
