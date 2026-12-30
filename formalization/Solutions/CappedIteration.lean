module
public import Solutions.CappedStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Iteration with the initial tail counted exactly once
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

def absorb (κ γ T K C : ℝ) := K*C / (shrink γ T - exp (-κ))

theorem absorb_pos (hm : γ*T < κ) (hk : 0 < K) (hc : 0 < C) :
    0 < absorb κ γ T K C :=
  div_pos (mul_pos hk hc) (sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg hm)))

theorem absorb_id (hm : γ*T < κ) (K C : ℝ) :
    exp (-κ)*absorb κ γ T K C + K*C = absorb κ γ T K C * shrink γ T := by
  have he : 0 < shrink γ T - exp (-κ) := sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg hm))
  unfold absorb
  field_simp
  ring

theorem absorb_update (hm : γ*T < κ) (hk : 0 < K) (hc : 0 < C)
    (he : shrink γ T * x ≤ y) (r : ℝ) :
    exp (-(r+κ))*(absorb κ γ T K C*x) + exp (-r)*(K*(C*x)) ≤
      exp (-r)*(absorb κ γ T K C*y) := by
  rw [neg_add,Real.exp_add]
  calc
    _ = exp (-r)*((exp (-κ)*absorb κ γ T K C+K*C)*x) := by ring
    _ ≤ _ := by
      rw [absorb_id hm, mul_assoc (absorb κ γ T K C)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (absorb_pos hm hk hc).le) (exp_pos _).le

theorem Flight.iterate (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y)
    {N : ℕ} (hn : ∀ j < N, dist (Samples Y T j) (Φ (θ j)) ≤ ρ)
    (hm : γ*T < κ) (hc : 0 < C) (e : ℕ → ℝ)
    (he : 0 ≤ e 0) (hl : ∀ j < N, shrink γ T * e j ≤ e (j+1))
    (hs : ∀ j < N, charge Y Φ T θ j ≤ C*e j) (r : ℝ) :
    gapAt ν r (Samples Y T N) (Φ (θ N)) ≤
      gapAt ν (r+N*κ) (Y 0) (Φ (θ 0)) + exp (-r)*(absorb κ γ T K C * e N) := by
  induction N generalizing r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,Samples]
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
      (mul_nonneg (absorb_pos hm f.constant hc).le he))
  | succ j ih =>
    have hj := Nat.lt_succ_self j
    have hh := f.full _ _ (hn j hj) r
    rw [hy.next f.span j] at hh
    have hp := f.pace (θ j+T) (θ (j+1)) r
    rw [abs_sub_comm,← sub_sub] at hp
    refine (gapAt_triangle _ _ _ _ _).trans ((add_le_add hh hp).trans ?_)
    rw [add_assoc,← mul_add,← mul_add]
    have hi := ih (fun i h => hn i (Nat.lt_succ_of_lt h))
      (fun i h => hl i (Nat.lt_succ_of_lt h)) (fun i h => hs i (Nat.lt_succ_of_lt h)) (r+κ)
    refine (add_le_add hi (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hs j hj) f.constant.le) (exp_pos _).le)).trans ?_
    rw [add_assoc,show r+κ+j*κ = r+(j.succ:ℝ)*κ by rw [Nat.cast_succ]; ring]
    exact add_le_add le_rfl (absorb_update hm f.constant hc (hl j hj) _)

end Attract

end PeriodicFronts
