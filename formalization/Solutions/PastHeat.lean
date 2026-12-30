module
public import Solutions.PastRetight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Heat regularization of a small L² error through both graph derivatives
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

def heatGain (ε t : ℝ) := max 1 (max (heatCost ε / √t) ((heatCost ε / √(t/2))^2))

theorem heatGain_pos (ε t : ℝ) : 0 < heatGain ε t := lt_max_of_lt_left one_pos

theorem smooth_orders (hε : 0 < ε) (ht : 0 < t) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ D) (hh : Bound₂ f C) :
    Orders (sweep (kernel ε t) f) (heatGain ε t*C) := by
  have hi := half_pos ht
  have ha := hh.heat hc.measurable hε ht
  have hu := hh.heatX hc.measurable hε ht
  have h₁ := sweep_bdd_cont (heatX_int hε hi) hc hb
  have h₂ := sweep_bdd_cont (heatX_int hε hi) h₁ (heatX_bdd hε hi hc hb)
  have hv := (hh.heatX hc.measurable hε hi).heatX h₁.measurable hε hi
  rw [← mul_assoc,← sq] at hv
  have hs := slideDerivative_of_deriv (heat_deriv hε ht hc hb)
    (sweep_bdd_cont (heatX_int hε ht) hc hb) hu.1
  have hr := slideDerivative_of_deriv (heatX_deriv hε ht hc hb) h₂ hv.1
  intro a ha' j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [diffN_zero,pow_zero,mul_one]
    exact ha.weaken (le_mul_of_one_le_left hh.nn (le_max_left _ _))
  · rw [diffN_one,pow_one]
    exact (hs.inc_bound ha').weaken (mul_le_mul_of_nonneg_right
      (hu.2.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hh.nn))
      ha'.le)
  exact (hs.double_bound hr ha').weaken (mul_le_mul_of_nonneg_right
    (hv.2.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hh.nn))
    (sq_nonneg _))

theorem heat_from_mass (hε : 0 < ε) (ht : 0 < t) (ha : 0 < a)
    (hf : JetBounds f (C*a)) (he : f =ᵐ[volume] deltaN p q)
    (hd : (∫ x, |deltaN p q x|) ≤ D*a) :
    Orders (sweep (kernel ε t) (deltaN p q)) (heatGain ε t * √(2*C*D) * a) := by
  have hi : Integrable (deltaN p q) := difference_integrable _ _
  have hb := fun x => (hf.point x).1
  have h₂ := Bound₂.l1 hi (he.mono fun x hx => hx ▸ hb x) hd
  rw [show 2*(C*a)*(D*a) = 2*C*D*a^2 by ring,sqrt_mul' _ (sq_nonneg a),sqrt_sq ha.le] at h₂
  rw [← sweep_congr (EventuallyEq.refl _ _) he,mul_assoc]
  exact smooth_orders hε ht hf.smooth.continuous hb (h₂.congr he.symm)

end PastFlow

end Attract

end PeriodicFronts
