module
public import Solutions.CappedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential data at the sampled times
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

def stepCost (κ γ T K C : ℝ) := 2 + absorb κ γ T K (2*C)

theorem stepCost_pos (hm : γ*T < κ) (hk : 0 < K) (hc : 0 < C) :
    0 < stepCost κ γ T K C :=
  add_pos (by norm_num) (absorb_pos hm hk (by positivity))

theorem cut_shift (hν : 0 ≤ ν) (hw : weighted (exponential d ν) p q < ⊤)
    (hm : γ*T < κ) (r : ℝ) (n : ℕ) :
    gapAt ν (r+n*κ) p q ≤ exp (-r)*(2*(shrink γ T ^ n * weightSize ν p q)) := by
  refine (gapAt_value hν hw _).trans ?_
  rw [← shrink_pow,neg_add,Real.exp_add, mul_assoc (exp (-r))]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  rw [Real.exp_le_exp,neg_le_neg_iff,mul_left_comm γ]
  exact mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg _)

theorem Flight.sample_decay (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y)
    (hn : NearTimes T ρ Y Φ θ) (h : Tracked ν γ T C Y Φ θ q)
    (hm : γ*T < κ) (hc : 0 < C) (hw : weighted (exponential d ν) (Y 0) q < ⊤)
    (r : ℝ) (j : ℕ) :
    gapAt ν r (Samples Y T j) (Φ (θ j)) ≤
      exp (-r)*(stepCost κ γ T K C * (shrink γ T ^ j * weightSize ν (Y 0) q)) := by
  let e := fun i : ℕ => shrink γ T ^ i * weightSize ν (Y 0) q
  have he : 0 ≤ e 0 := by simpa only [e,pow_zero,one_mul] using weightSize_nonneg ν (Y 0) q
  have hl (i : ℕ) (_hi : i < j) : shrink γ T * e i ≤ e (i+1) := by
    unfold e
    rw [pow_succ',mul_assoc]
  have hs (i : ℕ) (_hi : i < j) : charge Y Φ T θ i ≤ 2*C*e i :=
    (h.charge_le f.span i).trans
      (mul_le_mul_of_nonneg_left (envelope_power hw γ T i) (by positivity))
  have hh := f.iterate hy (fun i _ => hn i) hm (by positivity : 0 < 2*C) e he hl hs r
  rw [h.start] at hh
  refine hh.trans ((add_le_add (cut_shift f.pos.le hw hm r j) le_rfl).trans_eq ?_)
  unfold stepCost e
  ring

end Attract

end PeriodicFronts
