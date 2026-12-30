module
public import Solutions.GridHardyCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering the pressure difference from the scaled inequality
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}

theorem hardy_ratio (hb : 0 < b) (hy : 0 < y) (hT : 0 < T)
    (hp : 0 ≤ p) (hu : 0 ≤ u)
    (ht : k*θ*(b*e/y)*(a*s*θ*y/2) ≤ r*(m*θ)^2+T/(b*y^2)*u^2)
    (he : T*s^2+b*r*m^2*p^2 ≤ b*k*b*e*a*s/2*p^2) :
    s*θ*y ≤ p*u := by
  have hi : b*k*b*e*a*s/2*θ^2*y^2 ≤ b*r*m^2*θ^2*y^2+T*u^2 := by
    field_simp at ht
    linarith only [ht]
  apply le_of_sq_le_sq _ (mul_nonneg hp hu)
  apply le_of_mul_le_mul_left _ hT
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg p),
    mul_le_mul_of_nonneg_right he (mul_nonneg (sq_nonneg θ) (sq_nonneg y))]

theorem normalize_jump (hs : 0 < s) (hy : 0 < y) (hx : 0 ≤ x) (hh : x ≤ s*y) :
    ∃ θ ∈ Icc (0:ℝ) 1, s*θ*y = x := by
  refine ⟨x/(s*y),⟨div_nonneg hx (mul_pos hs hy).le,(div_le_one (mul_pos hs hy)).mpr hh⟩,?_⟩
  field_simp

end Grid

end PeriodicFronts
