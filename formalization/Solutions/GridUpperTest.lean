module
public import Solutions.GridOneCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exclusion on one upper pressure interval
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
variable {D : LineTest} {width₀ : ℕ}

structure UpperTest where
  rate : RateTest
  width : WidthTest
  panels : Partition
  comparison : LocalTest

def UpperTest.ok (A : UpperTest) (S : Frame) (n : ℕ) (L : Price) (i j : ℕ) :=
  let U := S.upperPrice L i
  A.rate.aboveOK S L U j &&
  A.width.ok S j A.rate.width A.rate.potential.rate &&
  A.comparison.aboveOK U &&
  A.comparison.chargedOK S n A.panels L U A.rate.slope

theorem UpperTest.exclude {A : UpperTest} (hn : Grid.Norm S (val n))
    (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w))
    (hi : val i ≤ TrialFlow.project d (G 0) w)
    (hj : TrialFlow.project d (G 0) w ≤ val j) (he : A.ok S n L i j = true) : False := by
  have hu := h.upperPrice (hp.occurs.1 0) hl ho.le hi
  simp only [UpperTest.ok,Bool.and_eq_true] at he
  obtain ⟨⟨⟨hr,hw⟩,hx⟩,hb⟩ := he
  have hs := A.rate.above hp h ho hl hu hj hr (A.width.cover hp h hj hw)
  apply A.comparison.displaced hp h (A.comparison.above hp ho hu hx) hn _ _ hb hs
  · rwa [min_eq_left ho.le]
  · rwa [max_eq_right ho.le]

end Grid

end PeriodicFronts
