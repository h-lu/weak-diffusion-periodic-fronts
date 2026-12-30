module
public import Solutions.PastLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The primitive equation with no first derivative and its exact observation point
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

variable {A : Vector}

theorem density_point (hn : FullProfile ε Φ n) (t : ℝ) (hy : y ∈ openLevels) :
    n t (pointAt d n t y) = (1+y)/2 := by
  have he := hn.level_quantile t hy
  unfold levelFn at he
  unfold pointAt
  linarith

theorem History.mass_time (h : History ε η ν T s Φ n A) (hc : RegularPeriodic ε η Φ)
    (t : ℝ) (hy : y ∈ openLevels) :
    HasDerivAt (fun r => (onLevels d s n A).G r y)
      (ε * pressure d n t y ^ 2 * deriv (deriv ((onLevels d s n A).G t)) y +
        7*(onLevels d s n A).e t * B y) t := by
  have hp := pressure_pos h.profile t hy
  have he : HasDerivAt (fun r => pointAt d n r y)
      (y*F (electric Φ t)-ε*deriv (pressure d n t) y) t :=
    (h.profile.position_time t hy).const_add d
  refine (h.path hc he).congr_deriv ?_
  rw [density_point h.profile t hy,(h.second t hy).deriv,mul_assoc ε,
    mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'),B]
  simp only [onLevels]
  ring

theorem History.sensor (h : History ε η ν T s Φ n A) (he : 0 < ε)
    (hc : RegularPeriodic ε η Φ) (hT : 0 < T) (ht : t ≤ s) :
    (onLevels d s n A).G t (crossLevel d n t) = A.G (t-s) 0 := by
  simp only [onLevels,pointAt,crossLevel,h.profile.quantile_level]
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd,h.symmetry he hc hT (sub_nonpos.mpr ht),sub_self]
  rw [abs_of_nonpos hd,add_neg_cancel]

theorem History.field_time (h : History ε η ν T s Φ n A) (he : 0 < ε)
    (hc : RegularPeriodic ε η Φ) (hT : 0 < T) (ht : t ≤ s) :
    HasDerivAt (onLevels d s n A).e
      (beta/η*(deriv PeriodicFronts.R (electric Φ t)*(onLevels d s n A).e t -
        (onLevels d s n A).G t (crossLevel d n t))) t := by
  rw [h.sensor he hc hT ht]
  refine (((h.linear.law (t-s)).electric).comp t ((hasDerivAt_id' t).sub_const s)).congr_deriv ?_
  simp only [Vector.rateE,electric,translates,show s+(t-s)=t by ring,
    mul_one,cubic_diag,onLevels]

end PastFlow

end Attract

end PeriodicFronts
