module
public import Solutions.ReturnConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite backward histories of the true physical period map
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

structure Chain (d : ℝ) where
  state : ℕ → X d
  phase : ℕ → ℝ
  amp : ℝ

structure Chain.Legal (c : Chain d) (ν T M a : ℝ) (n : ℕ)
    (U : Evolution d) (Φ : ℝ → X d) : Prop where
  pos : 0 < c.amp
  small : c.amp ≤ a
  terminal : c.amp = distZero (c.state 0) Φ
  best : ∀ i ≤ n, dist (c.state i) (Φ (c.phase i)) = distZero (c.state i) Φ
  close : ∀ i ≤ n, dist (c.state i) (Φ (c.phase i)) ≤ M*c.amp
  tight : ∀ i ≤ n, ∀ r : ℝ, 0 ≤ r →
    gapAt ν r (c.state i) (Φ (c.phase i)) ≤ M*(a+exp (-r))*c.amp
  step : ∀ i < n, U (base (c.state (i+1))) T = c.state i
  drift : ∀ i < n, |c.phase i-c.phase (i+1)-T| ≤ M*c.amp

def retract (Y Φ : ℝ → X d) (θ : ℕ → ℝ) (T : ℝ) (N : ℕ) : Chain d :=
  ⟨fun i => Samples Y T (N-i),fun i => θ (N-i),mismatch T Y Φ θ N⟩

def chainCost (κ T K L : ℝ) := exp 1 * (1+L*K+allowance κ T K L)

theorem chain_cost (hk : 0 < κ) (ht : 0 < T) (hK : 0 < K) (hl : 0 < L) :
    exp 1 ≤ chainCost κ T K L ∧
    L*K*exp 1 ≤ chainCost κ T K L ∧
    exp 1 * allowance κ T K L ≤ chainCost κ T K L := by
  have ha := allowance_pos hk ht hK hl
  unfold chainCost
  constructor
  · exact le_mul_of_one_le_right (exp_pos _).le
      ((le_add_of_nonneg_right (mul_pos hl hK).le).trans (le_add_of_nonneg_right ha.le))
  constructor
  · rw [mul_comm (L*K)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right ha.le)) (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (exp_pos _).le

theorem chain_tight (hk : 0 < κ) (ht : 0 < T) (hK : 0 < K) (hl : 0 < L)
    (hg : γ ≤ ceiling κ T) (hc : 2/C ≤ a) (r : ℝ) (ha : 0 < a) :
    (2/C + exp (-r)*absorb κ γ T K (1+L*K))*exp 1 ≤ chainCost κ T K L*(a+exp (-r)) := by
  obtain ⟨h₁,_,h₂⟩ := chain_cost hk ht hK hl
  rw [add_mul,mul_add (chainCost _ _ _ _),mul_comm (2/C),
    mul_comm _ (exp 1),mul_left_comm (exp 1),mul_comm (exp (-r))]
  exact add_le_add ((mul_le_mul_of_nonneg_left hc (exp_pos 1).le).trans
      (mul_le_mul_of_nonneg_right h₁ ha.le))
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (allowance_le hk ht hK hl hg) (exp_pos _).le).trans h₂)
      (exp_pos _).le)

end Attract

end PeriodicFronts
