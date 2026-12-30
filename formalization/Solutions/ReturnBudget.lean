module
public import Solutions.ReturnLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform separation of initial mass and errors in the bounded tests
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

theorem initial_budget (hm : γ*T < κ) (hr : 0 ≤ r) (j : ℕ) :
    gapAt ν (r+j*κ) (Y 0) (Φ (θ 0)) ≤
      (2/C) * barrier ν γ T C Y Φ θ j := by
  have ha : (j:ℝ)*T ≤ (r+j*κ)/γ := by
    rw [le_div_iff₀ h.pos]
    linarith only [hr,mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg j)]
  have hb := (gapAt_le_envelope f.pos.le γ ((r+j*κ)/γ) (Y 0) (Φ (θ 0))).trans
    (mul_le_mul_of_nonneg_left (envelope_antitone ν h.pos _ _ ha) (by norm_num))
  rw [mul_div_cancel₀ _ h.pos.ne'] at hb
  rw [barrier,← mul_assoc,div_mul_cancel₀ _ h.scale_pos.ne']
  exact hb

theorem budget (hd : δ ≤ ρ) (hl : 0 < L) (hm : γ*T < κ)
    (hr : 0 ≤ r) (hj : j ≤ N) :
    gapAt ν r (Samples Y T j) (Φ (θ j)) ≤
      (2/C + exp (-r)*absorb κ γ T K (1+L*K)) * barrier ν γ T C Y Φ θ j := by
  have hK := f.constant
  have hc : 0 < 1+L*K := by positivity
  have hs (i : ℕ) (hi : i < j) : charge Y Φ T θ i ≤
      (1+L*K)*barrier ν γ T C Y Φ θ i :=
    (h.nearest.charge_bound f h.follows hl (h.below f hd (hi.trans_le hj))).trans
      (mul_le_mul_of_nonneg_left (h.prior i (hi.trans_le hj)) hc.le)
  have he := f.iterate h.follows (fun i hi => h.below f hd (hi.trans_le hj)) hm hc
    (barrier ν γ T C Y Φ θ) (h.bound_nonneg 0) (fun i _ => h.forward_step f i) hs r
  rw [add_mul,mul_assoc (exp (-r))]
  exact he.trans (add_le_add (h.initial_budget f hm hr j) le_rfl)

theorem final_budget (hd : δ ≤ ρ) (hl : 0 < L) (hm : γ*T < κ)
    (hr : 0 ≤ r) (hjn : j+n = N) (hn : γ*(n*T) ≤ 1) :
    gapAt ν r (Samples Y T j) (Φ (θ j)) ≤
      (2/C + exp (-r)*absorb κ γ T K (1+L*K)) * (exp 1*mismatch T Y Φ θ N) := by
  have ha := absorb_pos hm f.constant (show 0 < 1+L*K by have := f.constant; positivity)
  have hC := h.scale_pos
  exact (h.budget f hd hl hm hr (by omega : j ≤ N)).trans
    (mul_le_mul_of_nonneg_left ((h.to_end f hjn).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hn) h.terminal_pos.le)) (by positivity))

end Peak

end Attract

end PeriodicFronts
