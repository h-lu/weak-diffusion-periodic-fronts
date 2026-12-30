module
public import Solutions.ObservationLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Euclidean estimates after averaging in the pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary Green TraceCost TrialFlow Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def quadratic (H X t : ℝ) := posRate H X t ^ 2 + negRate H X t ^ 2

def Fits (H X C t V : ℝ) :=
  quadratic H X 0 ≤ V^2 ∧ 0 ≤ V ∧ 0 ≤ V-C*(40/21*t) ∧
  quadratic H X t ≤ (V-C*(40/21*t))^2

theorem mono_zero (hx : 0 ≤ x) (H : ℝ) : quadratic H 0 0 ≤ quadratic H 0 x := by
  unfold quadratic posRate negRate
  linarith only [mul_nonneg (sq_nonneg H) hx,sq_nonneg (H*x)]

theorem fit_simple (hx : 0 ≤ x) (hC : 0 ≤ C)
    (h : 0 ≤ V-C*(40/21*x)) (hq : quadratic H 0 x ≤ (V-C*(40/21*x))^2) :
    Fits H 0 C x V := by
  have hh : 0 ≤ C*(40/21*x) := by positivity
  refine ⟨(mono_zero hx H).trans (hq.trans ?_),by linarith only [h,hh],h,hq⟩
  exact pow_le_pow_left₀ h (sub_le_self _ hh) _

theorem fit_upper (h : Fits H X C x V) (hT : 0 ≤ T) (hn : a^2+b^2 ≤ T^2) :
    upper a b (C*T) H X x ≤ V*T := by
  obtain ⟨hz,hv,hu,ht⟩ := h
  unfold quadratic at hz ht
  unfold upper slopeCost
  rcases le_total (charge a b (C*T) H X 1 - charge a b (C*T) H X 0) 0 with hh|hh
  · rw [max_eq_left hh,zero_mul,add_zero]
    simpa only [charge,mul_zero,add_zero] using coupled_bound hT hv hn hz
  rw [max_eq_right hh]
  have hs : charge a b (C*T) H X 0 +
      (charge a b (C*T) H X 1 - charge a b (C*T) H X 0)*x =
      charge a b (C*T) H X x := by
    unfold charge posRate negRate
    ring
  rw [hs,charge]
  linarith only [coupled_bound hT hu hn ht]

end ObservationRate

end PeriodicFronts
