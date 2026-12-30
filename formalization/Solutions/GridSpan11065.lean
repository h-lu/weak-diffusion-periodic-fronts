module
public import Solutions.GridSpan7360
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for distance from 11.065 to 19.276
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

theorem span11065 : Avoids 11065 12033 := by
  apply verify 4 201872659175 19256816976 17392287564 9739681037 7980000000
    2096254 544206986 28 4941977510 1090849735
  decide +kernel

theorem span12033 : Avoids 12033 13108 := by
  apply verify 5 226377792822 19942417107 18148461828 10163138625 7980000000
    1374765 440696802 28 4949453266 1012183785
  decide +kernel

theorem span13108 : Avoids 13108 14363 := by
  apply verify 5 255490859850 20714125617 18993200539 10636192303 7980000000
    911788 358890544 28 4954526772 936146259
  decide +kernel

theorem span14363 : Avoids 14363 15807 := by
  apply verify 5 289478672984 21567915988 19920885189 11155695707 7980000000
    599364 290973383 28 4958425368 864837018
  decide +kernel

theorem span15807 : Avoids 15807 17445 := by
  apply verify 5 328584969531 22497222052 20923471670 11717144137 7980000000
    393343 235715933 28 4961412499 799331678
  decide +kernel

theorem span17445 : Avoids 17445 19276 := by
  apply verify 5 372945159105 23492552013 21990149311 12314483616 7980000000
    259307 191384729 28 4963445069 740085749
  decide +kernel

end Grid

end PeriodicFronts
