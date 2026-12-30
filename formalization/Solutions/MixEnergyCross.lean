module
public import Solutions.MixEnergyRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Completion of squares for the potential and its first primitive
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

variable {H F Q : ℝ}

theorem h_le (hx : x ∈ openLevels) (ha : a₀ ∈ Icc k K) (hc : |c| ≤ K*M) :
    D.L*hTerm x a₀ c H F ≤ (4*D.L*K+(D.L*K)^2)*H^2 + M^2 - k*D.L*F^2 := by
  have hp := D.pos.le.trans ha.1
  have hu := mul_nonneg (B_pos hx).le (sq_nonneg H)
  have h₁ : hTerm x a₀ c H F ≤ a₀*(4*H^2 - F^2)+2*H*c := by
    have hh : 4*x^2*H^2 - 3*(F-2*x*H)^2 - F^2 - 2*B x*H^2 ≤ 4*H^2 - F^2 := by
      unfold B at hu ⊢
      linarith only [hu,sq_nonneg (F-2*x*H)]
    unfold hTerm
    linarith only [mul_le_mul_of_nonneg_left hh hp]
  have h₂ : H*c ≤ |H| * (K*M) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have h₃ : hTerm x a₀ c H F ≤ 4*K*H^2 - k*F^2 + 2*|H| * (K*M) := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ha.2 (sq_nonneg H),
      mul_le_mul_of_nonneg_right ha.1 (sq_nonneg F)]
  have hs : 2*(D.L*K)*|H| * M ≤ (D.L*K)^2*H^2 + M^2 := by
    rw [← sq_abs H]
    linarith only [sq_nonneg (D.L*K*|H| - M)]
  linarith only [hs,mul_le_mul_of_nonneg_left h₃ D.L_pos.le]

theorem f_le (hx : x ∈ openLevels) (ha : k ≤ a₀) (hc : |c| ≤ K*M)
    (hd : |b| ≤ 3*K) (hq : |Q| ≤ M) :
    D.N*fTerm x a₀ c b F Q ≤ (5*D.N*K)^2*F^2 + M^2 - k*D.N*Q^2 := by
  have hh : |b*Q+2*x*c| ≤ 5*K*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,mul_assoc 2,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₀ := D.K_pos
    linarith only [mul_le_mul hd hq (abs_nonneg _) (by positivity),
      abs_unit_mul (abs_level hx) hc]
  have h₁ : F*(b*Q+2*x*c) ≤ |F| * (5*K*M) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have h₂ : fTerm x a₀ c b F Q ≤ |F| * (5*K*M) - k*Q^2 :=
    sub_le_sub h₁ (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hs : 5*D.N*K*|F| * M ≤ (5*D.N*K)^2*F^2 + M^2 := by
    rw [← sq_abs F]
    linarith only [sq_nonneg (5*D.N*K*|F| - M),sq_nonneg (5*D.N*K*|F|),sq_nonneg M]
  linarith only [hs,mul_le_mul_of_nonneg_left h₂ D.N_pos.le]

end Scales

end Mix

end PeriodicFronts
