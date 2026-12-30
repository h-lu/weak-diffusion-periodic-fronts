module
public import Solutions.MixEnergyCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the highest derivative terms in the energy
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

variable {Q Z : ℝ}

theorem gradient_le (hk : 0 < k) (ha : k ≤ a₀) (hd : |b| ≤ 4*K) (hq : |Q| ≤ M) :
    Q*(b*Z)-a₀*Z^2 ≤ 4*K^2/k*M^2 := by
  have h₁ : Q*(b*Z) ≤ M*(4*K*|Z|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul hq (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      (by positivity) ((abs_nonneg _).trans hq)
  rw [div_mul_eq_mul_div,(le_div_iff₀ hk)]
  have hs := sq_nonneg (2*K*M-k*|Z|)
  have hu : (M*(4*K*|Z|)-k*Z^2)*k ≤ 4*K^2*M^2 := by
    rw [← sq_abs Z]
    linarith only [hs]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub h₁
    (mul_le_mul_of_nonneg_right ha (sq_nonneg Z))) hk.le).trans hu

theorem q_le (hk : 0 < k) (hx : x ∈ openLevels) (ha : k ≤ a₀) (hc : |c| ≤ K*M)
    (hd : |b| ≤ 4*K) (hu : |u| ≤ 5*K) (hq : |Q| ≤ M) :
    qTerm x a₀ c b u Q Z ≤ (7*K+4*K^2/k)*M^2 := by
  have h₀ := (abs_nonneg _).trans hu
  have hh : |u*Q+2*B x*c| ≤ 7*K*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,mul_assoc 2,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul hu hq (abs_nonneg _) h₀,abs_unit_mul (abs_B hx) hc]
  have h₁ : Q*(u*Q+2*B x*c) ≤ M*(7*K*M) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hq hh (abs_nonneg _) ((abs_nonneg _).trans hq)
  unfold qTerm
  linarith only [h₁,gradient_le (Z := Z) hk ha hd hq]

end Mix

end PeriodicFronts
