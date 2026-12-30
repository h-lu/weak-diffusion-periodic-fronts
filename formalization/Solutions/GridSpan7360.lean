module
public import Solutions.GridSpan6134
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Kernel checks for distance from 7.36 to 11.065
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

theorem span7360 : Avoids 7360 7736 := by
  apply verify 3 109589632828 16229602584 13966626891 7821311060 7821311060
    22947901 1802560481 28 4786020270 1626716675
  decide +kernel

theorem span7736 : Avoids 7736 8195 := by
  apply verify 4 118751560548 16579354633 14371557560 8048072235 7980000000
    16618407 1533446459 28 4825758921 1546053786
  decide +kernel

theorem span8195 : Avoids 8195 8756 := by
  apply verify 4 130212234705 16997058571 14851487020 8316832733 7980000000
    11538557 1277419904 28 4863025298 1456924689
  decide +kernel

theorem span8756 : Avoids 8756 9422 := by
  apply verify 4 144219725342 17479988560 15401839718 8625030244 7980000000
    7697429 1043141026 28 4892839188 1362605075
  decide +kernel

theorem span9422 : Avoids 9422 10194 := by
  apply verify 4 160848938825 18023595647 16016137697 8969037112 7980000000
    5013067 841706325 28 4915368536 1267835574
  decide +kernel

theorem span10194 : Avoids 10194 11065 := by
  apply verify 4 180124843944 18617867763 16682076211 9341962680 7980000000
    3233911 675977438 28 4931016059 1176062695
  decide +kernel

end Grid

end PeriodicFronts
