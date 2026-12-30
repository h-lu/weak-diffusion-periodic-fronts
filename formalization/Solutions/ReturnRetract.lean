module
public import Solutions.ReturnChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From a first violation to an arbitrarily long small physical history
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

theorem retract_legal (hn : n < N) (hb : γ*(n*T) ≤ 1) (hg : γ ≤ ceiling κ T)
    (hd : δ ≤ ρ) (hl : 0 < L) (ha : 0 < a) (hc : 2/C ≤ a) (hs : K*δ ≤ a) :
    (retract Y Φ θ T N).Legal ν T (chainCost κ T K L) a n U Φ := by
  obtain ⟨h₁,h₂,_⟩ := chain_cost f.margin f.span f.constant hl
  have hm := (mul_le_mul_of_nonneg_right hg f.span.le).trans_lt
    (ceiling_margin f.margin f.span)
  have hi {i : ℕ} (hij : i ≤ n) : γ*(i*T) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      f.span.le) h.pos.le).trans hb
  have hj {i : ℕ} (hij : i ≤ n) : mismatch T Y Φ θ (N-i) ≤
      exp 1*mismatch T Y Φ θ N := by
    exact (h.backward f (Nat.sub_add_cancel (hij.trans hn.le))).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hi hij)) h.terminal_pos.le)
  refine ⟨h.terminal_pos,(h.small_end f hd).trans hs,?_,?_,?_,?_,?_,?_⟩
  · simpa only [retract,Nat.sub_zero] using h.terminal_eq
  · intro i hi'
    change mismatch T Y Φ θ (N-i) = distZero (Samples Y T (N-i)) Φ
    obtain ⟨j,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N-i ≠ 0)
    rw [mismatch,he]
    exact h.nearest.best j
  · intro i hij
    exact (hj hij).trans (mul_le_mul_of_nonneg_right h₁ h.terminal_pos.le)
  · intro i hij r hr
    refine (h.final_budget f hd hl hm hr (Nat.sub_add_cancel (hij.trans hn.le))
      (hi hij)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (chain_tight f.margin f.span f.constant hl hg hc r ha)
      h.terminal_pos.le
  · intro i hij
    change U (base (Samples Y T (N-(i+1)))) T = Samples Y T (N-i)
    rw [h.follows.next f.span,show N-(i+1)+1 = N-i by omega]
  intro i hij
  have he := h.nearest.change f h.follows hl (h.below f hd (by omega : N-(i+1) < N))
  rw [show N-(i+1)+1 = N-i by omega] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hj hij) (mul_pos hl f.constant).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ h.terminal_pos.le

end Peak

end Attract

end PeriodicFronts
