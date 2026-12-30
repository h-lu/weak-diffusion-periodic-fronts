module
public import Solutions.GridLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic majorization of a line on the unit interval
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

def Dominates (a b c k : ℝ) :=
  ∀ θ ∈ Icc (0:ℝ) 1, k*θ ≤ a*θ^2+b*θ+c

theorem dominates_end (ha : 0 ≤ a) (hh : a ≤ c) (he : k ≤ a+b+c) :
    Dominates a b c k := by
  intro θ hθ
  have h₁ := (mul_le_of_le_one_right ha hθ.2).trans hh
  linarith only [mul_le_mul_of_nonneg_right he hθ.1,
    mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr h₁)]

theorem dominates_square (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : (max (k-b) 0)^2 ≤ 4*a*c) : Dominates a b c k := by
  intro θ hθ
  have hx : max (k-b) 0 * θ ≤ a*θ^2+c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg θ),sq_nonneg (a*θ^2-c)]
  linarith only [hx,mul_le_mul_of_nonneg_right (le_max_left (k-b) 0) hθ.1]

def dominatesOK (A B C K : Band) :=
  (A.le C && K.le (A+B+C)) || ((K-B)*(K-B)).le (4*A*C)

theorem dominates (ha : Hit P₁ a) (hb : Hit P₂ b) (hc : Hit P₃ c) (hk : Hit P₄ k)
    (he : dominatesOK P₁ P₂ P₃ P₄ = true) : Dominates a b c k := by
  simp only [dominatesOK,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with ⟨h₁,h₂⟩|hs
  · exact dominates_end ha.nn (ha.le hc h₁) (hk.le ((ha.add hb).add hc) h₂)
  exact dominates_square ha.nn hc.nn ((hk.clip hb).sq.le (((numeral 4).mul ha).mul hc) hs)

end Grid

end PeriodicFronts
