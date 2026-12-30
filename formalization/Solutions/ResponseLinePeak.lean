module
public import Solutions.ResponseLineRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An obstruction using a majorant on a longer interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseLine
open Stationary TrialFlow RationalResponse MeanTrace
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {D E : Weight} {J : ℝ}

open CutCost

def Margin (d : ℝ) (f : Shape) (w : ℝ → ℝ) (J a : ℝ) :=
  ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w (f.z sLow)), 0 < p →
    totalChange d f w p (f.z sLow) * J ≤ a

theorem first_pair (hp : Recur.Peak d w G)
    (hc : Caps d (G 0) w J c) (hj : ObservedCut.Global d (G 0) w J)
    (hh : Scales d (G 0) w s t) (hz : z ∈ Ioo (0:ℝ) 1) (he : (G 0).z sLow ≤ z)
    (h : Majorant D c s t z) (hm : Margin d (G 0) w J D.edge)
    (hC : 0 ≤ C) (hD : D.Fits z C) :
    let b := TrialFlow.trial d (G 0) w
    b.first+b.second ≤ C*b.Ni^2 := by
  have hf := hp.occurs.1 0
  have hw := hp.speed
  obtain ⟨E,h₁,h₂,h₃⟩ := Weight.pad hD ⟨hz.1.le,hz.2⟩ (hf.level low_band) he
  have hx := rows hc hf hw hh hz.1 he h h₁
  have hy : Edge d (G 0) w E E 0 := by
    apply ObservedCut.edge hp.near hf hw hj
    intro p h₀ h₄
    rw [add_zero]
    exact (hm p h₀ h₄).trans h₂
  simpa only [zero_mul,add_zero] using
    joint_bound hf hw (occurs_regular hp.occurs hp.near.low hw 0) hC h₃ h₃ hx hy

theorem obstruction (hp : Recur.Peak d w G)
    (hc : Caps d (G 0) w J c) (hj : ObservedCut.Global d (G 0) w J)
    (hh : Scales d (G 0) w s t) (hz : z ∈ Ioo (0:ℝ) 1) (he : (G 0).z sLow ≤ z)
    (h : Majorant D c s t z) (hm : Margin d (G 0) w J D.edge)
    (hC : 0 ≤ C) (hD : D.Fits z C)
    (ht : tailNorm d (G 0) w ≤ T)
    (hb : let b := TrialFlow.trial d (G 0) w
          b.third ≤ k*b.Ni*b.No) :
    (1-2*C)*EdgeGain.budget d ≤ (k+J*T)^2 := by
  have hi := first_pair hp hc hj hh hz he h hm hC hD
  refine ObservedCut.necessary hp hj ?_ ht
  dsimp only at hi hb ⊢
  linarith only [hi,hb]

end ResponseLine

end PeriodicFronts
