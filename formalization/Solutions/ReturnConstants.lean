module
public import Solutions.ReturnBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform error constants on histories of arbitrary finite duration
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

def ceiling (κ T : ℝ) := κ/(2*T)
def allowance (κ T K L : ℝ) := absorb κ (ceiling κ T) T K (1+L*K)

theorem ceiling_pos (hk : 0 < κ) (ht : 0 < T) : 0 < ceiling κ T := by
  unfold ceiling
  positivity

theorem ceiling_margin (hk : 0 < κ) (ht : 0 < T) : ceiling κ T*T < κ := by
  unfold ceiling
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 2*T)]
  linarith only [mul_pos hk ht]

theorem allowance_pos (hk : 0 < κ) (ht : 0 < T) (hK : 0 < K) (hl : 0 < L) :
    0 < allowance κ T K L :=
  absorb_pos (ceiling_margin hk ht) hK (by positivity)

theorem allowance_le (hk : 0 < κ) (ht : 0 < T) (hK : 0 < K) (hl : 0 < L)
    (hg : γ ≤ ceiling κ T) :
    absorb κ γ T K (1+L*K) ≤ allowance κ T K L := by
  have he : 0 < shrink (ceiling κ T) T - exp (-κ) :=
    sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (ceiling_margin hk ht)))
  exact div_le_div₀ (by positivity) le_rfl he
    (sub_le_sub (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hg ht.le))) le_rfl)

theorem short_rate (hk : 0 < κ) (ht : 0 < T) (n : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ ceiling κ T ∧ γ*(n*T) ≤ 1 := by
  let b := (n:ℝ)*T + 1
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min (ceiling κ T) (1/b),lt_min (ceiling_pos hk ht) (by positivity),min_le_left _ _,?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (n:ℝ)*T)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  unfold b
  linarith

theorem large_cost (hK : 0 < K) (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ exp 1*(K+1)^n < C ∧ 2/C ≤ a := by
  let x := exp 1 * (K+1)^n
  have hx : 0 < x := by unfold x; positivity
  refine ⟨1+x+2/a,by linarith only [hx,show 0 < 2/a by positivity],
    by change x < _; linarith only [show 0 < 2/a by positivity],?_⟩
  rw [div_le_iff₀ (by positivity),mul_add a,mul_div_cancel₀ _ ha.ne']
  exact le_add_of_nonneg_left (by positivity)

end Attract

end PeriodicFronts
