module
public import Solutions.ScaledTailBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Testing a concave quadratic on a fixed interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {A₀ B₀ u₀ v₀ : ℝ}

def Quadratic (a b m t : ℝ) : Prop :=
  a^2 ≤ b*t ∨ (b*m ≤ a ∧ 2*a*m ≤ t + b*m^2)

theorem Quadratic.bound (h : Quadratic a b m t) (hb : 0 < b) (hx : x ∈ Icc 0 m) :
    2*a*x-b*x^2 ≤ t := by
  rcases h with h|⟨h₁,h₂⟩
  · apply le_of_mul_le_mul_left _ hb
    linarith only [h,sq_nonneg (a-b*x)]
  linarith only [h₂,mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h₁),
    mul_nonneg hb.le (sq_nonneg (m-x))]

def TailTest (a s m l r t : ℝ) : Prop :=
  a^2*r ≤ (s*a*r+l^2)*t ∨
    ((s*a*r+l^2)*m ≤ a*r ∧ 2*a*m*r ≤ t*r + (s*a*r+l^2)*m^2)

theorem TailTest.local_bound (h : TailTest a s m l r t)
    (hl : 0 < l) (hr : 0 < r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hx : x ∈ Icc 0 m) :
    2*a*x-(s*a+l^2/r)*x^2 ≤ t := by
  apply Quadratic.bound _ (by positivity) hx
  rcases h with h|⟨h₁,h₂⟩
  · left
    apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm,add_mul,div_mul_cancel₀ _ hr.ne']
    exact h
  right
  constructor
  · apply le_of_mul_le_mul_right _ hr
    rw [mul_right_comm,add_mul,div_mul_cancel₀ _ hr.ne']
    exact h₁
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul t,mul_right_comm _ (m^2),add_mul,div_mul_cancel₀ _ hr.ne']
  exact h₂

end ScaledTail

end PeriodicFronts
