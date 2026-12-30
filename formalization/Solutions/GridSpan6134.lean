module
public import Solutions.GridInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for distance from 6.134 to 7.36
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}
variable {S : Slab}

theorem span6134 : Avoids 6134 6284 := by
  apply verify 3 83110151186 15069837426 12600264549 7056148149 7056148149
    74341054 3253134173 40 4538896622 1884125106
  decide +kernel

theorem span6284 : Avoids 6284 6488 := by
  apply verify 3 86349892007 15238110121 12801041626 7168583312 7168583312
    63999003 3016750783 40 4582496544 1846534386
  decide +kernel

theorem span6488 : Avoids 6488 6758 := by
  apply verify 3 90755939523 15458007635 13062031492 7314737637 7314737637
    52261349 2724434414 40 4635014272 1797027746
  decide +kernel

theorem span6758 : Avoids 6758 7032 := by
  apply verify 3 96587473001 15678010079 13321661560 7460130475 7460130475
    40134692 2385997864 28 4694529706 1754211484
  decide +kernel

theorem span7032 : Avoids 7032 7360 := by
  apply verify 3 102505399567 15937377452 13625955625 7630535152 7630535152
    30935009 2093753813 28 4741590803 1694159086
  decide +kernel

end Grid

end PeriodicFronts
