module
public import Solutions.MeanTracePad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A homogeneous polynomial majorant for a response along a ray
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseLine
open Stationary TrialFlow RationalResponse MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {d₀ d₁ d₂ d₃ d₄ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}

def quad (a b c l r : ℝ) := a*l^2 + b*l*r + c*r^2

def quartic (d₀ d₁ d₂ d₃ d₄ l r : ℝ) :=
  d₀*l^4 + d₁*l^3*r + d₂*l^2*r^2 + d₃*l*r^3 + d₄*r^4

def Test (a b u v d₀ d₁ d₂ d₃ d₄ : ℝ) : Prop :=
  u ≤ a*d₀ ∧ 4*u+v ≤ a*d₁+b*d₀ ∧ 6*u+4*v ≤ a*d₂+b*d₁ ∧
    4*u+6*v ≤ a*d₃+b*d₂ ∧ u+4*v ≤ a*d₄+b*d₃ ∧ v ≤ b*d₄

theorem multiply (l r a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    quad a₀ a₁ a₂ l r * quad b₀ b₁ b₂ l r =
    quartic (a₀*b₀) (a₀*b₁+a₁*b₀) (a₀*b₂+a₁*b₁+a₂*b₀)
      (a₁*b₂+a₂*b₁) (a₂*b₂) l r := by
  unfold quad quartic
  ring

theorem linear (h : Test a b u v d₀ d₁ d₂ d₃ d₄)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (he : l+r=1) :
    u*l+v*r ≤ (a*l+b*r)*quartic d₀ d₁ d₂ d₃ d₄ l r := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  calc
    _ = (u*l+v*r)*(l+r)^4 := by rw [he,one_pow,mul_one]
    _ ≤ _ := by
      unfold quartic
      linarith only [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ l^5),
        mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ l^4*r),
        mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ l^3*r^2),
        mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ l^2*r^3),
        mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ l*r^4),
        mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ r^5)]

end ResponseLine

end PeriodicFronts
