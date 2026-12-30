module
public import Solutions.TransportSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform boundary terms on each compact time interval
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

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

structure Limits (ε s t C : ℝ) (β W P : ST) : Prop where
  nonneg : 0 ≤ C
  loss_le : ∀ u ∈ Icc s t, ∀ x, loss ε β W P u x ≤ C
  edge_le : ∀ u ∈ Icc s t, ∀ x, endCost ε β W u x ≤ C
  probe_le : ∀ u ∈ Icc s t, ∀ x, W u x ≤ C

theorem Drift.limits (d : Drift ε h β j) (w : Test W P) (hs : 0 < s) (t : ℝ) :
    ∃ C, Limits ε s t C β W P := by
  obtain ⟨a,ha,h₁⟩ := (d.loss_reg w).bounded s t hs
  obtain ⟨b,hb,h₂⟩ := (d.end_reg w).bounded s t hs
  obtain ⟨c,hc,h₃⟩ := w.smooth.zero.bounded s t hs
  refine ⟨a+b+c,by positivity,fun u hu x => ?_,fun u hu x => ?_,fun u hu x => ?_⟩
  · exact (le_abs_self _).trans ((h₁ _ hu _).trans (by linarith only [hb,hc]))
  · exact (le_abs_self _).trans ((h₂ _ hu _).trans (by linarith only [ha,hc]))
  exact (le_abs_self _).trans ((h₃ _ hu _).trans (by linarith only [ha,hb]))

def allowance (D C e l r : ℝ) := D + C*e*(2+r-l)

def account (D C e l r : ℝ) (h : ST) (u : ℝ) :=
  C*(edge h u r + edge h u l) + allowance D C e l r

theorem Drift.account_le (d : Drift ε h β j) (w : Test W P)
    (hb : Budget ε T D h β j W P) (hs : 0 < s) (ht : t ≤ T) (he : 0 < e)
    (hc : Limits ε s t C β W P) (hr : l ≤ r) (hu : u ∈ Icc s t) :
    (∫ x in Icc l r, productRate ε e h β j W P u x) ≤ account D C e l r h u := by
  have ha := d.slice w hb ⟨hs.trans_le hu.1,hu.2.trans ht⟩ he hr (hc.loss_le _ hu)
  have h₁ := (le_abs_self _).trans (current_bound he (hc.edge_le _ hu r) h)
  have h₂ := (neg_le_abs _).trans (current_bound he (hc.edge_le _ hu l) h)
  unfold account allowance
  linarith only [ha,h₁,h₂]

theorem Drift.edge_cont (d : Drift ε h β j) (hs : 0 < s) (t x : ℝ) :
    ContinuousOn (fun u => edge h u x) (Icc s t) :=
  fun u hu => (d.edge_reg.time (hs.trans_le hu.1) x).continuousWithinAt

end Transport

end Attract

end PeriodicFronts
