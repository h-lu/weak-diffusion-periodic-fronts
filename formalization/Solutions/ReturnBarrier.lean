module
public import Solutions.ReturnPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Backward growth of the error up to the first violation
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

theorem scale_pos : 0 < C := zero_lt_one.trans_le h.scale

theorem bound_nonneg (j : ℕ) : 0 ≤ barrier ν γ T C Y Φ θ j :=
  mul_nonneg h.scale_pos.le (envelope_nonneg _ _ _ _ _)

theorem terminal_pos : 0 < mismatch T Y Φ θ N := (h.bound_nonneg N).trans_lt h.last

theorem terminal_eq : mismatch T Y Φ θ N = distZero (Samples Y T N) Φ := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.stop.ne'
  rw [mismatch,hi]
  exact h.nearest.best i

include f

theorem barrier_le (j : ℕ) : barrier ν γ T C Y Φ θ j ≤ δ :=
  (mul_le_mul_of_nonneg_left (envelope_le_dist f.pos h.pos _ _
    (mul_nonneg (Nat.cast_nonneg j) f.span.le)) h.scale_pos.le).trans h.small

theorem below (hd : δ ≤ ρ) (hj : j < N) : mismatch T Y Φ θ j ≤ ρ :=
  (h.prior j hj).trans ((h.barrier_le f _).trans hd)

theorem forward_step (j : ℕ) :
    shrink γ T * barrier ν γ T C Y Φ θ j ≤ barrier ν γ T C Y Φ θ (j+1) := by
  have he := envelope_segment h.pos f.span.le le_rfl ν (j*T) (Y 0) (Φ (θ 0))
  unfold barrier shrink
  rw [step_time,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.scale_pos.le
  rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact he

theorem to_end (hjn : j+n = N) :
    barrier ν γ T C Y Φ θ j ≤ exp (γ*(n*T))*mismatch T Y Φ θ N := by
  have he := envelope_segment h.pos (mul_nonneg (Nat.cast_nonneg n) f.span.le)
    le_rfl ν (j*T) (Y 0) (Φ (θ 0))
  rw [← add_mul,← Nat.cast_add,hjn] at he
  refine (mul_le_mul_of_nonneg_left he h.scale_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.last.le (exp_pos _).le

theorem backward (hjn : j+n = N) :
    mismatch T Y Φ θ j ≤ exp (γ*(n*T))*mismatch T Y Φ θ N := by
  rcases Nat.eq_zero_or_pos n with ha|ha
  · rw [ha,Nat.add_zero] at hjn
    rw [hjn,ha,Nat.cast_zero,zero_mul,mul_zero,Real.exp_zero,one_mul]
  exact (h.prior j (by omega)).trans (h.to_end f hjn)

end Peak

end Attract

end PeriodicFronts
