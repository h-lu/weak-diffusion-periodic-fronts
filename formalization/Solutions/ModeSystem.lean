module
public import Solutions.PastEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The primitive mode and the neutral mode in common level coordinates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


def tangent (ε : ℝ) (E : ℝ → ℝ) (Q : Positions) : Mode where
  e := deriv E
  G t y := B y * F (E t) + 2*ε*inverseSlope Q t y

structure Mode.Regular (P : Mode) : Prop where
  field : ContDiff ℝ ∞ P.e
  mass : ∀ t : ℝ, ∀ {y}, y ∈ openLevels →
    ContDiffAt ℝ ∞ (Function.uncurry P.G) (t,y)

structure Mode.Equation (ε η s : ℝ) (E : ℝ → ℝ) (Q : Positions) (Z : ℝ → ℝ)
    (P : Mode) : Prop extends P.Regular where
  primitive : ∀ t : ℝ, ∀ {y}, y ∈ openLevels →
    HasDerivAt (fun r => P.G r y)
      (ε * inverseSlope Q t y ^ 2 * deriv (deriv (P.G t)) y + 7*P.e t * B y) t
  voltage : ∀ {t}, t ≤ s → HasDerivAt P.e
    (beta/η*(deriv PeriodicFronts.R (E t)*P.e t - P.G t (Z t))) t
  even : ∀ {t}, t ≤ s → ∀ {y}, y ∈ openLevels → P.G t (-y) = P.G t y

def Mode.Aligned (T s : ℝ) (P J : Mode) : Prop :=
  ∃ C > (0:ℝ), ∀ j : ℕ, ∃ b : ℝ, ∀ t : ℝ, j*T+(t-s) ∈ Icc 0 T →
    |P.e t - b*J.e t| ≤ C ∧
    ∀ y ∈ openLevels, |P.G t y - b*J.G t y| ≤ C*√(B y)

def Mode.Free (s : ℝ) (P J : Mode) : Prop :=
  ∀ b : ℝ, ¬ ∀ t : ℝ, t ≤ s → P.e t = b*J.e t ∧
    ∀ y ∈ openLevels, P.G t y = b*J.G t y

theorem tangent_point (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    tangentG ε (electric Φ) n t (pointAt d n t y) =
      (tangent ε (electric Φ) (quantile d n)).G t y := by
  rw [tangentG,density_point hn t hy]
  simp only [tangent,hn.pressure_eq t hy,pointAt,B]
  ring

theorem SmoothHistory.equation (h : SmoothHistory ε η ν T s Φ n A)
    (hε : 0 < ε) (hc : RegularPeriodic ε η Φ) (hT : 0 < T) :
    (onLevels d s n A).Equation ε η s (electric Φ) (quantile d n) (crossLevel d n) := by
  refine ⟨⟨h.field.comp (contDiff_id.sub contDiff_const),fun t {y} hy => ?_⟩,
    fun t {y} hy => h.mass_time hc t hy,fun ht => h.field_time hε hc hT ht,?_⟩
  · exact (h.mass.contDiffAt.comp (t,y) (f := fun z : ℝ × ℝ =>
      (z.1-s, d+quantile d n z.1 z.2)) (g := Function.uncurry A.G)
      ((contDiffAt_fst.sub contDiffAt_const).prodMk
        (contDiffAt_const.add (h.profile.quantile_smoothAt t hy))))
  · intro t ht y hy
    simp only [onLevels,pointAt,h.profile.quantile_odd t hy,← sub_eq_add_neg]
    exact (h.toHistory.symmetry hε hc hT (sub_nonpos.mpr ht) _).symm


end PastFlow

end Attract

end PeriodicFronts
