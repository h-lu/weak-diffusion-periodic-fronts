module
public import Solutions.CappedDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Controlling the comparison with one fixed time translate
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

def allCost (κ γ T K C : ℝ) :=
  exp K*stepCost κ γ T K C + K*C + K*(C/(1-shrink γ T))

theorem allCost_pos (hg : 0 < γ) (ht : 0 < T) (hm : γ*T < κ)
    (hk : 0 < K) (hc : 0 < C) : 0 < allCost κ γ T K C := by
  have ha := stepCost_pos hm hk hc
  have hb := sub_pos.mpr (shrink_lt hg ht)
  unfold allCost
  positivity

namespace Flight
variable (f : Flight ν T κ K ρ U Φ) (hy : Follows U Y)
    (hn : NearTimes T ρ Y Φ θ) (h : Tracked ν γ T C Y Φ θ q)
    (hm : γ*T < κ) (hc : 0 < C) (hw : weighted (exponential d ν) (Y 0) q < ⊤)
include f hy hn h hm hc hw

theorem fixed_on (r : ℝ) (j : ℕ) (ha : a ∈ Icc (0:ℝ) T)
    (hu : |lag θ T j - u| ≤
      (C / (1 - shrink γ T)) * (shrink γ T ^ j * weightSize ν (Y 0) q)) :
    gapAt ν r (Y (j*T+a)) (Φ (j*T+a+u)) ≤
      exp (-r)*(allCost κ γ T K C * (shrink γ T ^ j * weightSize ν (Y 0) q)) := by
  have hh := f.subinterval hy hn j ha r
  have hd : dist (Samples Y T j) (Φ (θ j)) ≤ C*(shrink γ T ^ j * weightSize ν (Y 0) q) :=
    (h.sampled f.span j).trans (mul_le_mul_of_nonneg_left (envelope_power hw γ T j) hc.le)
  have hs := f.sample_decay hy hn h hm hc hw (r-K) j
  have hp := f.pace (θ j+a) (j*T+a+u) r
  rw [show θ j+a-(j*T+a+u) = lag θ T j - u by unfold lag; ring] at hp
  have hl {v w : ℝ} (he : v ≤ w) : exp (-r)*(K*v) ≤ exp (-r)*(K*w) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he f.constant.le) (exp_pos _).le
  refine (gapAt_triangle _ _ _ _ _).trans ((add_le_add
    (hh.trans (add_le_add hs (hl hd))) (hp.trans (hl hu))).trans_eq ?_)
  rw [show -(r-K) = -r+K by ring, Real.exp_add]
  unfold allCost
  ring

theorem fixed_all (hg : 0 < γ) :
    ∃ u : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ r : ℝ,
      gapAt ν r (Y t) (Φ (t+u)) ≤ exp (-r) *
        (allCost κ γ T K C * exp (γ*T) * exp (-(γ*t)) * weightSize ν (Y 0) q) := by
  obtain ⟨u,hu⟩ := h.geometric f.span hc hg hw
  refine ⟨u,fun t ht r => ?_⟩
  let j := phaseIndex T t
  let a := t - (j:ℝ)*T
  have ha : a ∈ Icc (0:ℝ) T := phaseIndex_mem f.span ht
  have he : (j:ℝ)*T+a = t := add_sub_cancel _ _
  have hh := f.fixed_on hy hn h hm hc hw r j ha (hu j)
  have hs := shrink_span hg ha.2 j
  rw [he] at hh hs
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [mul_assoc (allCost _ _ _ _ _) (exp (γ*T)),mul_assoc (allCost _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (weightSize_nonneg _ _ _))
    (allCost_pos hg f.span hm f.constant hc).le

end Flight

end Attract

end PeriodicFronts
