module
public import Solutions.GridHighPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the two ends of the pressure range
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

def Frame.startOK (S : Frame) (L : Price) (i : ℕ) :=
  decide (i ≤ L.plain) || S.closeLow i

theorem Inside.start (h : Inside d (G 0) S) (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w)) (he : S.startOK L i = true) :
    val i < TrialFlow.project d (G 0) w := by
  simp only [Frame.startOK,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with hi|hw
  · exact ((mono hi).trans hl.1).trans_lt ho
  exact h.closeLow hp ho hw

def Frame.upperPrice (S : Frame) (L : Price) (i : ℕ) :=
  L.both (S.price i)

theorem Inside.upperPrice (h : Inside d f S)
    (hf : f.Valid d) (hl : L.Bounds f c) (ho : c ≤ p) (hi : val i ≤ p) :
    (S.upperPrice L i).Bounds f p := (hl.mono hf ho).both (h.price hi)

theorem upper_skip (ha : F.ok S = true) (he : S.highOK j = true)
    (ht : S.startOK F.price j = true) : NoUpper S := by
  intro d w G hp h ho
  exact (h.start hp ho (F.bound hp h ha) ht).not_ge (h.high hp ho he)

def RateTest.aboveOK (I : RateTest) (S : Frame) (L U : Price) (j : ℕ) :=
  I.ok S && I.jumpOK S L U j && S.lossOK L U j I.cost

theorem RateTest.above (hp : Recur.Peak d w G)
    (h : Inside d (G 0) S) (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (center d (G 0) w))
    (hu : U.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (hj : TrialFlow.project d (G 0) w ≤ val j) (he : I.aboveOK S L U j = true)
    (hw : PowerHardy.OneCover d (G 0) w (1/Ceiling.scaled d) (TrialFlow.project d (G 0) w)
      (val I.potential.rate) (val I.width)) :
    Slope d (G 0) w I.slope := by
  simp only [RateTest.aboveOK,Bool.and_eq_true] at he
  obtain ⟨⟨ht,hj'⟩,hc⟩ := he
  obtain ⟨ha,hb⟩ := I.jump_bound h hp.near hl hu hj ht hj'
  exact I.applies hp h ho ht ha (h.lossOK hp ho hl hu hj hc) hb hw

end Grid

end PeriodicFronts
