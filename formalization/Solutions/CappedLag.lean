module
public import Solutions.CappedTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single limiting phase with an explicit geometric tail bound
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

def shrink (γ T : ℝ) := exp (-(γ*T))
theorem shrink_pos (γ T : ℝ) : 0 < shrink γ T := exp_pos _
theorem shrink_lt (hg : 0 < γ) (ht : 0 < T) : shrink γ T < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hg ht))

theorem shrink_pow (γ T : ℝ) (j : ℕ) :
    exp (-(γ*(j*T))) = shrink γ T ^ j := by
  unfold shrink
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem shrink_span (hg : 0 < γ) (ha : a ≤ T) (j : ℕ) :
    shrink γ T ^ j ≤ exp (γ*T) * exp (-(γ*(j*T+a))) := by
  rw [← shrink_pow,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ha hg.le]

def weightSize (ν : ℝ) (p q : X d) := (weighted (exponential d ν) p q).toReal

theorem weightSize_nonneg (ν : ℝ) (p q : X d) : 0 ≤ weightSize ν p q :=
  ENNReal.toReal_nonneg

theorem envelope_power (hw : weighted (exponential d ν) p q < ⊤) (γ T : ℝ) (j : ℕ) :
    envelope ν γ (j*T) p q ≤ shrink γ T ^ j * weightSize ν p q := by
  rw [← shrink_pow]
  exact envelope_value hw _ _

theorem Tracked.geometric (h : Tracked ν γ T C Y Φ θ q)
    (hT : 0 < T) (hc : 0 < C) (hg : 0 < γ)
    (hw : weighted (exponential d ν) (Y 0) q < ⊤) :
    ∃ u : ℝ, ∀ j : ℕ, |lag θ T j - u| ≤
      (C / (1 - shrink γ T)) * (shrink γ T ^ j * weightSize ν (Y 0) q) := by
  let m := weightSize ν (Y 0) q
  have hi (j : ℕ) : dist (lag θ T j) (lag θ T (j+1)) ≤ C*m * shrink γ T ^ j := by
    rw [lag_dist,mul_assoc,mul_comm m]
    exact (h.step j).trans (mul_le_mul_of_nonneg_left (envelope_power hw γ T j) hc.le)
  have hr := shrink_lt hg hT
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (shrink γ T) (C*m) hr hi)
  refine ⟨u,fun j => ?_⟩
  rw [← Real.dist_eq]
  refine (dist_le_of_le_geometric_of_tendsto (shrink γ T) (C*m) hr hi hu j).trans_eq ?_
  unfold m
  ring

end Attract

end PeriodicFronts
