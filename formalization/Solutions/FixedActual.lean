module
public import Solutions.FixedTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Actual exterior mass with the full displacement deduction
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Radial Moving

theorem actual_le (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) (hy : y ∈ levels) :
    actualMass (G t) (1-y) + Sweep.reach (G t)*(1-y)^2 ≤ Ceiling.scaled d * volumeFactor y := by
  rw [actual_level _ hy]
  obtain ⟨_,_,_,h⟩ := Ceiling.massceil hn hw ho
  refine mass_upper hy (low_int (ho.1 t)) ?_
  intro x hx
  have he : low (G t) x + Sweep.reach (G t) = (G t).vel sHigh x / width := by
    rw [low,Sweep.reach,disp,← add_div]
    unfold Shape.vel
    ring
  rw [he]
  exact ((h t).2.2 x hx).1

theorem excess_le (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) (hy : y ∈ levels)
    (hq : 0 < q) :
    q * (actualMass (G t) (1-y) - mass (G t) w q (1-y)) ≤
      (q*Ceiling.scaled d - 1)*volumeFactor y -
        q*(Sweep.reach (G t) - JointMass.tariff (G t))*(1-y)^2 := by
  linarith only [mul_le_mul_of_nonneg_left (actual_le hn hw ho t hy) hq.le,
    mass_ge (ho.1 t) hw hq hy]

end FixedTail

end PeriodicFronts
