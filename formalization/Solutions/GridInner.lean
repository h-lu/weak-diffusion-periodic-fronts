module
public import Solutions.GridObserver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The combined interior and observation estimates
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow ObservationRate
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {l₀ r₀ θ h₀ : ℕ}

structure Inner where
  observation : Observer
  interior : Interior
  projection : ℕ
  actual : ℕ

def Inner.ok (S : Inner) (j i a b : ℕ) :=
  S.observation.ok j i a b &&
    S.interior.ok i S.observation.rate S.projection S.actual

variable {S : Inner} {m₀ d₀ : ℕ}

theorem Inner.first (hp : Recur.Peak d w G)
    (hz : (G 0).z sLow ∈ Icc (val j) (val i)) (hm : val m₀ ≤ scaledMass d)
    (hd : Sweep.reach (G 0) ≤ val d₀)
    (hs : ResponseLine.Scales d (G 0) w (val S.projection) (val S.actual))
    (he : ResponseLine.Margin d (G 0) w (val S.observation.rate) (val S.interior.weight.edge))
    (h : S.ok j i m₀ d₀ = true) :
    let b := TrialFlow.trial d (G 0) w
    b.first+b.second ≤ val S.interior.bound*b.Ni^2 := by
  unfold ok at h
  obtain ⟨ho,hi⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hj,hc⟩ := Observer.response hp hz hm hd ho
  exact interior_bound hp hc hj hs hz.2 he hi

theorem Inner.necessary (hp : Recur.Peak d w G)
    (hz : (G 0).z sLow ∈ Icc (val j) (val i)) (hm : val m₀ ≤ scaledMass d)
    (hd : Sweep.reach (G 0) ≤ val d₀)
    (hs : ResponseLine.Scales d (G 0) w (val S.projection) (val S.actual))
    (he : ResponseLine.Margin d (G 0) w (val S.observation.rate) (val S.interior.weight.edge))
    (h : S.ok j i m₀ d₀ = true)
    (ht : CutCost.tailNorm d (G 0) w ≤ T)
    (hb : let b := TrialFlow.trial d (G 0) w
          b.third ≤ k*b.Ni*b.No) :
    (1-2*val S.interior.bound)*EdgeGain.budget d ≤ (k+val S.observation.rate*T)^2 := by
  unfold ok at h
  obtain ⟨ho,hi⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hj,hc⟩ := Observer.response hp hz hm hd ho
  exact Grid.necessary hp hc hj hs hz.2 he hi ht hb

end Grid

end PeriodicFronts
