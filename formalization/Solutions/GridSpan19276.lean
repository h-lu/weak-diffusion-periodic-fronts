module
public import Solutions.GridSpan11065
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for distance from 19.276 to 35.033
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

theorem span19276 : Avoids 19276 21294 := by
  apply verify 5 422532159782 24542819725 23108800634 12940928357 7980000000
    172629 156154699 28 4964904995 687176939
  decide +kernel

theorem span21294 : Avoids 21294 23545 := by
  apply verify 6 478642629903 25663690305 24295918726 13605714488 7980000000
    116524 128293481 28 4965952777 639208265
  decide +kernel

theorem span23545 : Avoids 23545 26062 := by
  apply verify 6 542297631670 26861682748 25558103739 14312538095 7980000000
    79248 105801105 28 4966850156 595549582
  decide +kernel

theorem span26062 : Avoids 26062 28833 := by
  apply verify 6 613474726050 28121610908 26879205099 15052354857 7980000000
    54208 87503851 28 4967468899 556249613
  decide +kernel

theorem span28833 : Avoids 28833 31835 := by
  apply verify 6 691834570518 29425754028 28240780208 15814836918 7980000000
    37471 72751631 28 4967928652 521208032
  decide +kernel

theorem span31835 : Avoids 31835 35033 := by
  apply verify 6 776726758570 30754267998 29622485830 16588592066 7980000000
    26281 60927840 28 4968213994 490190256
  decide +kernel

end Grid

end PeriodicFronts
