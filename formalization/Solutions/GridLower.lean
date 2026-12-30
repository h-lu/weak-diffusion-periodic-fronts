module
public import Solutions.GridLowerSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two ways to exclude a projection below the center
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

structure LowerTest where
  project : ProjectFloor
  pivot : ℕ
  slope : ℕ
  panels : Partition
  comparison : LocalTest

def LowerTest.ok (A : LowerTest) (S : Frame) (n : ℕ) (U : Price) :=
  let L := A.project.lower S
  A.project.ok S && U.widthOK S A.pivot &&
    S.lowerOK L.plain A.pivot A.slope &&
    A.comparison.commonOK S L &&
    A.comparison.chargedOK S n A.panels L U A.slope

theorem LowerTest.noLower {A : LowerTest} (hn : Grid.Norm S (val n))
    (ha : F.ok S = true) (he : A.ok S n F.price = true) : NoLower S := by
  intro d w G hp h ho
  simp only [LowerTest.ok,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨hj,hw⟩,hs⟩,hx⟩,hb⟩ := he
  have hl := A.project.lower_bound hp h ho hj
  have hu := F.bound hp h ha
  have hi := radius_below hp h ho hu hw
  have hk := lower_slope hp h ho hl.1 hi hs
  apply A.comparison.displaced hp h (A.comparison.common hp h hl hx) hn _ _ hb hk
  · rwa [min_eq_right ho.le]
  · rwa [max_eq_left ho.le]

inductive Lower where
  | skip (radius : ℕ)
  | check (test : LowerTest)

def Lower.ok (A : Lower) (S : Frame) (n : ℕ) (U : Price) :=
  match A with
  | .skip i => U.widthOK S i && decide (S.radius.hi < i)
  | .check J => J.ok S n U

theorem Lower.noLower {A : Lower} (hn : Grid.Norm S (val n))
    (ha : F.ok S = true) (he : A.ok S n F.price = true) : NoLower S := by
  cases A with
  | skip i =>
    obtain ⟨hw,hi⟩ := Bool.and_eq_true_iff.mp he
    exact pivot_skip ha hw (of_decide_eq_true hi)
  | check K => exact K.noLower hn ha he

end Grid

end PeriodicFronts
