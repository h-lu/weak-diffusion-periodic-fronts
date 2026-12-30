module
public import Solutions.EdgePeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Peak tests with the one-sided exterior estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open CenterLaw

def score (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  2*(∫ x in Ico 0 (f.z sLow), inner d f w p x) + chargeSum d f w p / budget d

theorem peak_score (hp : Recur.Peak d w G) :
    ∃ p ∈ uIcc (center d (G 0) w) (CenterLaw.base (G 0) w), 0 < p ∧
      (TrialFlow.trial d (G 0) w).Ni^2 ≤ score d (G 0) w p := by
  have hf := hp.occurs.1 0
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  obtain ⟨p,hp',h₀,he⟩ := combined hp.near hf hp.speed hr
  refine ⟨p,hp',h₀,?_⟩
  have h := threshold hp
  dsimp only at h
  rw [he] at h
  have hc := budget_pos hp.near
  rw [score,← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right h hc.le,
    charge_pair hp.near hf hp.speed hr p (budget d)]

theorem by_score (h : ∀ d w G, Recur.Peak d w G →
    ∀ p ∈ uIcc (center d (G 0) w) (CenterLaw.base (G 0) w), 0 < p →
      score d (G 0) w p < (TrialFlow.trial d (G 0) w).Ni^2) :
    Classification ∧ Stability := by
  apply Recur.reduce_to_peaks
  intro d w G hp
  obtain ⟨p,hm,hp',he⟩ := peak_score hp
  exact (h d w G hp p hm hp').not_ge he

theorem by_balance (h : ∀ d w G, Recur.Peak d w G →
    let b := TrialFlow.trial d (G 0) w
    2*(b.first+b.second+b.third+b.fourth) < b.Ni^2 + budget d*b.No^2) :
    Classification ∧ Stability :=
  Recur.reduce_to_peaks fun _ _ _ hp => (h _ _ _ hp).not_ge (threshold hp)

end EdgeGain

end PeriodicFronts
