module
public import Solutions.GridSpan19276
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for distance from 35.033 to 50.568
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

theorem span35033 : Avoids 35033 38383 := by
  apply verify 6 867161541179 32086991135 31003897606 17362182661 7980000000
    18764 51482234 28 4968555825 462913638
  decide +kernel

theorem span38383 : Avoids 38383 42262 := by
  apply verify 7 963556840772 33564117746 32530242341 18216935712 7980000000
    13673 43946720 32 4968842842 429014116
  decide +kernel

theorem span42262 : Avoids 42262 46402 := by
  apply verify 7 1075727453460 35072068660 34083964951 19087020374 7980000000
    9837 37275700 32 4968972121 405752077
  decide +kernel

theorem span46402 : Avoids 46402 50249 := by
  apply verify 7 1195445508764 36417372230 35466768485 19861390353 7980000000
    7175 31835037 28 4969093401 394587362
  decide +kernel

theorem span50249 : Avoids 50249 50568 := by
  apply verify 7 1306690764502 36526702563 35579020037 19924251222 7980000000
    5498 27867419 16 4909535780 437571001
  decide +kernel

end Grid

end PeriodicFronts
