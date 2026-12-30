module
public import Solutions.GridPricePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One check for the interior contribution at every smaller level
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

structure Interior where
  weight : Profile
  bound : ℕ
  pieces : Path

def Interior.ok (I : Interior) (z rate s t : ℕ) : Bool :=
  decide (0 < z ∧ z < base) && I.weight.major rate s t z &&
    I.weight.passes z I.bound I.pieces

variable {I : Interior} {rate i₁ i₂ J : ℕ}

theorem interior_ok (h : I.ok i rate i₁ i₂ = true) :
    val i ∈ Ioo (0:ℝ) 1 ∧
    ResponseLine.Majorant I.weight.weight (val rate) (val i₁) (val i₂) (val i) ∧
    I.weight.weight.Fits (val i) (val I.bound) := by
  simp only [Interior.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz,hi⟩,hm⟩,hp⟩ := h
  exact ⟨⟨pos hz,(level hi).2⟩,I.weight.passed hi.le hm,passed hi hp⟩

theorem interior_bound (hp : Recur.Peak d w G)
    (hc : RationalResponse.Caps d (G 0) w (val J) (val rate))
    (hj : ObservedCut.Global d (G 0) w (val J))
    (hh : ResponseLine.Scales d (G 0) w (val i₁) (val i₂))
    (he : (G 0).z sLow ≤ val i)
    (hm : ResponseLine.Margin d (G 0) w (val J) (val I.weight.edge))
    (h : I.ok i rate i₁ i₂ = true) :
    let b := TrialFlow.trial d (G 0) w
    b.first + b.second ≤ val I.bound*b.Ni^2 := by
  obtain ⟨hz,h₁,h₂⟩ := interior_ok h
  exact ResponseLine.first_pair hp hc hj hh hz he h₁ hm (nn _) h₂

theorem necessary (hp : Recur.Peak d w G)
    (hc : RationalResponse.Caps d (G 0) w (val J) (val rate))
    (hj : ObservedCut.Global d (G 0) w (val J))
    (hh : ResponseLine.Scales d (G 0) w (val i₁) (val i₂))
    (he : (G 0).z sLow ≤ val i)
    (hm : ResponseLine.Margin d (G 0) w (val J) (val I.weight.edge))
    (h : I.ok i rate i₁ i₂ = true)
    (ht : CutCost.tailNorm d (G 0) w ≤ T)
    (hb : let b := TrialFlow.trial d (G 0) w
          b.third ≤ k*b.Ni*b.No) :
    (1-2*val I.bound)*EdgeGain.budget d ≤ (k+val J*T)^2 := by
  obtain ⟨hz,h₁,h₂⟩ := interior_ok h
  exact ResponseLine.obstruction hp hc hj hh hz he h₁ hm (nn _) h₂ ht hb

end Grid

end PeriodicFronts
