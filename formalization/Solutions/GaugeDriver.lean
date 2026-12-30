module
public import Solutions.GaugeActive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed scalar driver from the exact moving observation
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


def driverC (k L : ℝ) := ((1/k)^2+driftC k L)*(1+2/k)

theorem driverC_pos (hk : 0 < k) (hL : 0 < L) : 0 < driverC k L := by
  have := driftC_pos hk hL
  unfold driverC
  positivity

theorem driven_error (h : Reference H₀ W k K ε η) (hg : Gradient k K L) (hL : 0 < L)
    (hp : Mix.Smooth (P.G t)) (hs : Local (strip (P.G t)) (H₀.P.z t) M) :
    |P.speed ε H₀.P.Q H₀.P.z t - 7*B (H₀.P.z t)*P.e t| ≤
      driverC k L*(|P.read H₀.P.z t|+M) := by
  let z := H₀.P.z t
  let N := |P.G t z|+M
  have hh : 0 ≤ inverseSlope H₀.P.Q t z ∧ inverseSlope H₀.P.Q t z ≤ 1/k :=
    (h.frame₁ 0).inv_bound t
  have hd : |ε*inverseSlope H₀.P.Q t z^2| ≤ (1/k)^2 := by
    rw [abs_of_nonneg (mul_nonneg h.visc.le (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) h.left.2.2.1).trans
      (pow_le_pow_left₀ hh.1 hh.2 2)
  have hu : |P.G t 0| ≤ N/k := strip_origin h.pos (h.read₁ t).data.cut hs.value
  have hx := strip_recover hp (h.level t) hs hu
  have hm : M+2*(N/k) ≤ (1+2/k)*N := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_rfl
  have h₁ := mul_le_mul hd (hx.2.trans hm) (abs_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul (level_drift h hg t) (hx.1.trans hm) (abs_nonneg _)
    (driftC_pos h.pos hL).le
  rw [← abs_mul] at h₁ h₂
  have hv := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  unfold Mode.speed Mode.read driverC
  apply le_trans (le_of_eq (congrArg abs (show _ =
    ε*inverseSlope H₀.P.Q t z^2*deriv (deriv (P.G t)) z +
      deriv H₀.P.z t * deriv (P.G t) z from by unfold z; ring)))
  exact hv.trans_eq (by unfold N z; ring)

variable {A₀ : Sample d}

theorem Sample.Valid.driven (h : A₀.Valid W k K) (hg : Gradient k K L) (hL : 0 < L)
    (ha : A₀.Active k M) (hj : j < 2*A₀.last) :
    Driven (k/2) (driverC k L) M (A₀.H.left j)
      (Xv A₀.H A₀.ε A₀.raw A₀.clock j) (Zv A₀.H A₀.ε A₀.raw A₀.clock j)
      (Vv A₀.H A₀.ε A₀.raw A₀.clock j) := by
  intro t ht
  have hz := (h.read₁ t).data
  have hs := ha t (ht.2.trans (h.turn hj)) _ hz.level hz.cut
  refine ⟨7*B (A₀.H.P.z t),⟨by linarith only [h.pos,hz.cut],
    by linarith only [B_le_one (A₀.H.P.z t)]⟩,?_⟩
  have he := driven_error h.toReference hg hL (P := A₀.variation) (h.regular_space t) hs
  rw [h.abs_z]
  have hu := Mix.abs_unit_mul (h.orient j).abs_eq.le he
  unfold Vv Xv velocity horizontal
  exact le_trans (le_of_eq (congrArg abs (by unfold Sample.variation; ring))) hu


end Gauge

end PastFlow

end Attract

end PeriodicFronts
