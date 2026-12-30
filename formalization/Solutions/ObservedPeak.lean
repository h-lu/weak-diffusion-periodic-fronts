module
public import Solutions.ObservedFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The high-observation alternative at a positive entropy maximum
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open TrialFlow TraceCost AnchorError CenterLaw
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def innerCost (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q : ℝ) :=
  bulkCost f w + jumpCost d f w p (-ShiftMode.high f w) +
    joinCost d f w q (reference f w - center d f w)

def estimate (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q : ℝ) :=
  innerCost d f w p q +
    (CutCost.tailNorm d f w * AnchorError.budget f w)^2 / EdgeGain.budget d

theorem inner_bound (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    ∃ p ∈ uIcc (reference f w) (CenterLaw.base f w), 0 < p ∧
    ∃ q ∈ uIcc (center d f w) (reference f w), 0 < q ∧
      let b := TrialFlow.trial d f w
      2 * (b.first + b.second + b.third) ≤ innerCost d f w p q := by
  obtain ⟨p,hp,h₁,q,hq,h₂,he⟩ := secants hn hf hw (reference_pos hf hw)
  refine ⟨p,hp,h₁,q,hq,h₂,?_⟩
  dsimp only at he ⊢
  rw [he,innerCost,show CenterLaw.base f w - reference f w = -ShiftMode.high f w by
    rw [high_eq,neg_sub],mul_add,mul_add]
  exact add_le_add (add_le_add (at_high hn hf hw hr) (jump_le hn hf hw hr h₁ _))
    (join_le hn hf hw hr h₂ _)

theorem peak_bound (h : Recur.Peak d w G) :
    ∃ p ∈ uIcc (reference (G 0) w) (CenterLaw.base (G 0) w), 0 < p ∧
    ∃ q ∈ uIcc (center d (G 0) w) (reference (G 0) w), 0 < q ∧
      (TrialFlow.trial d (G 0) w).Ni^2 ≤ estimate d (G 0) w p q := by
  have hf := h.occurs.1 0
  have hr := occurs_regular h.occurs h.near.low h.speed 0
  obtain ⟨p,hp,h₁,q,hq,h₂,hi⟩ := inner_bound h.near hf h.speed hr
  refine ⟨p,hp,h₁,q,hq,h₂,?_⟩
  have ho := fourth h.near hf h.speed hr (EdgeGain.budget d)
  have hb := EdgeGain.threshold h
  have hc := EdgeGain.budget_pos h.near
  dsimp only at hi ho hb
  rw [estimate,← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [ho,mul_le_mul_of_nonneg_right hb hc.le,mul_le_mul_of_nonneg_right hi hc.le]

end ObservedMean

end PeriodicFronts
