module
public import Solutions.ReturnBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A necessary lower bound on the duration of a violating segment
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

namespace Peak
variable {N j n : ℕ} (h : Peak ν γ T C L δ U Φ Y θ N)
  (f : Flight ν T κ K ρ U Φ)
include h

include f

theorem growth_step (hd : δ ≤ ρ) (hj : j < N) :
    mismatch T Y Φ θ (j+1) ≤ K*mismatch T Y Φ θ j := by
  have hh := f.localDist _ _ (h.below f hd hj) T (right_mem_Icc.mpr f.span.le)
  rw [h.follows.next f.span j] at hh
  rw [mismatch,h.nearest.best j]
  exact (distZero_le _ _ _).trans hh

theorem small_end (hd : δ ≤ ρ) : mismatch T Y Φ θ N ≤ K*δ := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.stop.ne'
  have hl : i < N := by omega
  rw [hi]
  exact (h.growth_step f hd hl).trans
    (mul_le_mul_of_nonneg_left ((h.prior i hl).trans (h.barrier_le f _)) f.constant.le)

theorem grow (hd : δ ≤ ρ) (hj : j ≤ N) :
    mismatch T Y Φ θ j ≤ (K+1)^j * dist (Y 0) (Φ (θ 0)) := by
  induction j with
  | zero => simp only [mismatch,Samples,Nat.cast_zero,zero_mul,pow_zero,one_mul,le_refl]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (h.growth_step f hd hj).trans (mul_le_mul
      (le_add_of_nonneg_right zero_le_one) (ih (Nat.le_of_succ_le hj))
      dist_nonneg (add_nonneg f.constant.le zero_le_one))

theorem long (hd : δ ≤ ρ) (hn : γ*(n*T) ≤ 1) (hc : exp 1 * (K+1)^n < C) :
    n < N := by
  by_contra! he
  have hx := h.grow f hd (le_refl N)
  have hi : 0 < dist (Y 0) (Φ (θ 0)) := by
    by_contra! hz
    rw [le_antisymm hz dist_nonneg,mul_zero] at hx
    exact h.terminal_pos.not_ge hx
  have h₁ := h.to_end f (show 0+N = N from Nat.zero_add N)
  rw [barrier,Nat.cast_zero,zero_mul,envelope_initial f.pos.le] at h₁
  have h₂ : exp (γ*(N*T)) ≤ exp 1 :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) f.span.le) h.pos.le).trans hn)
  have h₃ := pow_le_pow_right₀ (le_add_of_nonneg_left f.constant.le : 1 ≤ K+1) he
  have h₄ := h₁.trans (mul_le_mul h₂
    (hx.trans (mul_le_mul_of_nonneg_right h₃ hi.le)) h.terminal_pos.le (exp_pos _).le)
  rw [← mul_assoc] at h₄
  exact (mul_lt_mul_of_pos_right hc hi).not_ge h₄

end Peak

end Attract

end PeriodicFronts
