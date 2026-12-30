module
public import Solutions.GridThird
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The boundary weight at a fixed upper cap radius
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

def endCondition (U R C : Band) :=
  (U.scale 1 2+(R*R)/U).le (C+R)

theorem edge_end (hu : Hit P ρ) (hr : Hit Q r) (hc : Hit R C) (hp : 0 < P.lo)
    (he : endCondition P Q R = true) :
    ρ/2-r+r^2/ρ ≤ C := by
  have ht := ((hu.quot 2).add (hr.sq.div hu hp)).le (hc.add hr) he
  rw [Nat.cast_ofNat] at ht
  linarith only [ht]

structure EdgeTest where
  price : Price
  width : ℕ
  cost : ℕ

def EdgeTest.ok (A : EdgeTest) (S : Frame) (rate e : ℕ) : Bool :=
  let U := atGrid S.cap.hi
  let L := atGrid S.radius.lo
  let R := atGrid S.radius.hi
  let C := atGrid A.cost
  decide (0 < S.cap.hi) && A.price.widthOK S A.width &&
    R.le (C+(atGrid A.width).scale 1 2) && (R.scale 1 2).le C &&
    endCondition U L C && endCondition U R C &&
    (C*atGrid rate).le (atGrid e)

theorem edge_checked {B : EdgeTest} {e : ℕ}
    (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (hl : B.price.Bounds (G 0) (TrialFlow.project d (G 0) w))
    (hr : B.price.Bounds (G 0) (press (G 0) w ((G 0).z sLow)))
    (he : B.ok S rate e = true) :
    ResponseLine.Margin d (G 0) w (val rate) (val e) := by
  have hf := hp.occurs.1 0
  simp only [EdgeTest.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hs,hw⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := he
  have hh := width_between h hp.near hf hp.speed hl hr hw
  have ha := (grid S.radius.hi).le ((grid B.cost).add ((grid B.width).quot 2)) h₁
  have hb := ((grid S.radius.hi).quot 2).le (grid B.cost) h₂
  rw [Nat.cast_ofNat] at ha hb
  exact ResponseLine.margin hp.near hf hp.speed (fun p hx _ => hh p hx)
    h.radius.interval (pos hs) h.cap.2 (sub_le_iff_le_add.mpr ha) hb
    (edge_end (grid S.cap.hi) (grid S.radius.lo) (grid B.cost) hs h₃)
    (edge_end (grid S.cap.hi) (grid S.radius.hi) (grid B.cost) hs h₄)
    (nn rate) (((grid B.cost).mul (grid rate)).le (grid e) h₅)

end Grid

end PeriodicFronts
