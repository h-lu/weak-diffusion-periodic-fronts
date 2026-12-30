module
public import Solutions.GridPriceBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using price bounds on the three projection branches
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

def LocalTest.commonOK (B : LocalTest) (S : Frame) (L : Price) :=
  decide (B.inner.projection ≤ L.scaled ∧
          B.inner.actual ≤ (S.price S.minimum).scaled) &&
  B.edge.price.le (L.common (S.price S.boundary))

theorem LocalTest.common (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (hl : L.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (he : B.commonOK S L = true) : B.Applies d (G 0) w := by
  obtain ⟨hx,hu⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hi,hj⟩ := of_decide_eq_true hx
  exact ⟨h.scales hp hl hi hj,(hl.left _).weaken hu,((h.boundary hp).right _).weaken hu⟩

def LocalTest.aboveOK (B : LocalTest) (L : Price) :=
  decide (B.inner.projection ≤ L.scaled ∧ B.inner.actual ≤ L.scaled) &&
  B.edge.price.le L

theorem LocalTest.above (hp : Recur.Peak d w G)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w)
    (hl : L.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (he : B.aboveOK L = true) : B.Applies d (G 0) w := by
  have hf := hp.occurs.1 0
  obtain ⟨hx,hu⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hi,hj⟩ := of_decide_eq_true hx
  have hb := hl.weaken hu
  exact ⟨⟨(mono hi).trans hl.2,(ResponseLine.above hf hp.speed ho
    ((mono hj).trans hl.2)).2⟩,hb,hb.mono hf
      (CutCost.project_above hf hp.speed ho (right_mem_Icc.mpr (hf.level low_band).1))⟩

def ProjectFloor.lower (A : ProjectFloor) (S : Frame) :=
  A.price.both (S.price S.boundary)

theorem ProjectFloor.lower_bound {A : ProjectFloor} (hp : Recur.Peak d w G)
    (h : Inside d (G 0) S) (ho : TrialFlow.project d (G 0) w < center d (G 0) w)
    (he : A.ok S = true) : (A.lower S).Bounds (G 0) (TrialFlow.project d (G 0) w) := by
  have hf := hp.occurs.1 0
  exact (A.bound hp h ho he).both ((h.boundary hp).mono hf
    (CutCost.project_below hf hp.speed ho (right_mem_Icc.mpr (hf.level low_band).1)))

end Grid

end PeriodicFronts
