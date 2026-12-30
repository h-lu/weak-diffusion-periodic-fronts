module
public import Solutions.GaugeControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of the velocity of the moving observation level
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


def Gradient (k K L : ℝ) : Prop :=
  ∀ i : Stretched.Index k K, ∀ x, |deriv (Stretched.pressureFamily i) x| ≤ L

def driftC (k L : ℝ) := (1/k)*(14+(L+2*k⁻¹))

theorem driftC_pos (hk : 0 < k) (hL : 0 < L) : 0 < driftC k L := by
  unfold driftC
  positivity

theorem pressure_derivative (h : Reference H₀ W k K ε η) (t ξ : ℝ) :
    deriv (inverseSlope H₀.P.Q t) (tanh ξ) =
      deriv (ratio H₀.P.Q t) ξ - 2*tanh ξ*ratio H₀.P.Q t ξ := by
  have hc : ContDiff ℝ ∞ (ratio H₀.P.Q t) := by
    obtain ⟨i,hi⟩ := h.pressure_index t
    rw [hi]
    exact (Stretched.pressure_bounds h.pos h.big 1).smooth i
  have hd := (stretchWeight_deriv ξ).fun_mul ((hc.differentiable (by simp) ξ).hasDerivAt)
  have hf := (Mix.diff (Twin.Coupling.inv_smooth (h.read₁ t)) (stretch_mem ξ)).comp ξ
    (stretch_deriv ξ)
  have he := hd.unique (hf.congr_of_eventuallyEq (Eventually.of_forall (ratio_identity _ t)))
  rw [stretchWeight] at he
  apply mul_right_cancel₀ (B_pos (stretch_mem ξ)).ne'
  linarith only [he]

theorem pressure_gradient (h : Reference H₀ W k K ε η) (hg : Gradient k K L)
    (t : ℝ) (hx : x ∈ openLevels) :
    |deriv (inverseSlope H₀.P.Q t) x| ≤ L+2*k⁻¹ := by
  let ξ := artanh x
  have he : tanh ξ = x := tanh_artanh hx
  rw [← he,pressure_derivative h]
  obtain ⟨i,hi⟩ := h.pressure_index t
  have hu := h.ratio_range t ξ
  have hp := (inv_pos.mpr h.big).trans_le hu.1
  apply (abs_sub _ _).trans
  refine add_le_add (by rw [hi]; exact hg i ξ) ?_
  rw [mul_assoc,abs_mul,abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (Mix.abs_unit_mul (abs_tanh_lt_one ξ).le
    ((abs_of_pos hp).le.trans hu.2)) two_pos.le

theorem level_drift (h : Reference H₀ W k K ε η) (hg : Gradient k K L) (t : ℝ) :
    |deriv H₀.P.z t| ≤ driftC k L := by
  have hh : 0 ≤ inverseSlope H₀.P.Q t (H₀.P.z t) ∧
      inverseSlope H₀.P.Q t (H₀.P.z t) ≤ 1/k := (h.frame₁ 0).inv_bound t
  have hu : |F (electric H₀.P.Y t)| ≤ 14 := by
    rw [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    have he : |electric H₀.P.Y t| ≤ 2 := (h.frame₁ 0).electric_bound t
    linarith only [he]
  have hz := h.level t
  rw [h.level_rate,abs_mul,abs_neg,abs_of_nonneg hh.1]
  unfold driftC
  refine mul_le_mul hh.2 ((abs_sub _ _).trans ?_) (abs_nonneg _) (one_div_pos.mpr h.pos).le
  exact add_le_add (Mix.abs_unit_mul (Mix.abs_level hz) hu)
    (Mix.abs_unit_mul ((abs_of_pos h.visc).le.trans h.left.2.2.1) (pressure_gradient h hg _ hz))


end Gauge

end PastFlow

end Attract

end PeriodicFronts
