module
public import Solutions.GridHardyRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper branch slope from the Hardy family
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}
variable {I : RateTest}

theorem RateTest.positive (he : I.ok S = true) :
    I.potential.ok = true ∧ 0 < S.ceiling.lo ∧ 0 < val I.width ∧ 0 < val I.jump := by
  simp only [RateTest.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,he.1.2.1,pos he.1.2.2.1,pos he.1.2.2.2⟩

theorem RateTest.applies (hp : Recur.Peak d w G)
    (h : Inside d (G 0) S) (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (he : I.ok S = true)
    (hj : TrialFlow.project d (G 0) w-center d (G 0) w ≤
      val I.jump * (TrialFlow.project d (G 0) w-1/Ceiling.scaled d))
    (hc : val I.cost * (TrialFlow.project d (G 0) w-center d (G 0) w) ≤
      UpperPrice.loss d (G 0) w (TrialFlow.project d (G 0) w) (TrialFlow.project d (G 0) w))
    (hl : val I.potential.ratio ≤ TrialFlow.project d (G 0) w/(1/Ceiling.scaled d))
    (hw : PowerHardy.OneCover d (G 0) w (1/Ceiling.scaled d) (TrialFlow.project d (G 0) w)
      (val I.potential.rate) (val I.width)) :
    Slope d (G 0) w I.slope := by
  have hf := hp.occurs.1 0
  obtain ⟨ht,_,ht',hs⟩ := I.positive he
  exact family_bound (one_div_pos.mpr (Ceiling.scaled_pos hp.near.low))
    (PowerHardy.floor_project hp) hs ht' (hf.level low_band).1
    ho.le hj hc hl (Potential.fit ht) hw (above_restricted hp ho)
    (I.bound h hp.near hf he)

end Grid

end PeriodicFronts
