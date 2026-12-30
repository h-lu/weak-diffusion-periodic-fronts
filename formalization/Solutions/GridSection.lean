module
public import Solutions.GridTiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Combining a verified subdivision with the reach and radius bounds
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
variable {i j n o : ℕ} {P Q R : Band} {S : Frame}

structure PairCover where
  range : Band
  tree : Tiling

def PairCover.ok (A : PairCover) (P Q : Band) : Bool :=
  let S : Frame := ⟨P,Q,A.range⟩
  S.reachOK && A.tree.ok S

theorem PairCover.cover {A : PairCover} (he : A.ok P Q = true) : EmptyPair P Q := by
  obtain ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp he
  exact (Tiling.exclude ht).pair hr

structure Section where
  start : ℕ
  pieces : PairCover

def Section.ok (A : Section) (P : Band) : Bool :=
  validStart P A.start && A.pieces.ok P ⟨A.start,min P.hi (point 90000)⟩

theorem Section.cover {A : Section} (he : A.ok P = true) : EmptyCap P := by
  obtain ⟨hr,hp⟩ := Bool.and_eq_true_iff.mp he
  exact (PairCover.cover hp).close hr

theorem EmptyCap.subset (h : EmptyCap P) (hl : P.lo ≤ Q.lo) (hu : Q.hi ≤ P.hi) :
    EmptyCap Q :=
  fun _ _ _ hp hc => h hp ⟨hc.lower hl,hc.upper hu⟩

end Grid

end PeriodicFronts
