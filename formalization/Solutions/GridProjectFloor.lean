module
public import Solutions.GridCenterFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous projection bounds below the center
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

structure ProjectFloor where
  price : Price
  cut : ℕ
  otherCut : ℕ

def ProjectFloor.ok (A : ProjectFloor) (S : Frame) :=
  A.price.ok && decide (0 < S.reach.lo) &&
  S.insideLow (atGrid A.price.plain) (upMul A.price.plain S.reach.hi) A.cut S.crossing.lo &&
  S.insideLow (atGrid A.price.scaled/S.reach) A.price.scaled A.otherCut S.crossing.lo

theorem ProjectFloor.bound {A : ProjectFloor} (hp : Recur.Peak d w G)
    (h : Inside d (G 0) S)
    (ho : TrialFlow.project d (G 0) w < center d (G 0) w) (he : A.ok S = true) :
    A.price.Bounds (G 0) (TrialFlow.project d (G 0) w) := by
  simp only [ProjectFloor.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨h₀,hd⟩,hl⟩,hu⟩ := he
  have hf := hp.occurs.1 0
  have hh := Sweep.reach_pos hf
  have h₁ := h.project_low hp.near hf hp.speed ho (grid _) (Price.pos h₀).1
    (mul_high hh.le le_rfl h.reach.2) hl
  have h₂ := h.project_low hp.near hf hp.speed ho ((grid _).div h.reach hd)
    (div_pos (Price.pos h₀).2 hh) (div_mul_cancel₀ _ hh.ne').le hu
  exact ⟨h₁.le,((div_lt_iff₀ hh).mp h₂).le⟩

def Frame.projectHigh (S : Frame) (i : ℕ) :=
  decide (0 < i) && S.insideHigh (atGrid i) (downMul i S.reach.lo) S.crossing.hi

theorem Inside.projectHigh (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (ho : center d f w < TrialFlow.project d f w) (he : S.projectHigh i = true) :
    TrialFlow.project d f w < val i := by
  obtain ⟨hi,h₀⟩ := Bool.and_eq_true_iff.mp he
  exact h.project_high hn hf hw ho (grid i) (pos (of_decide_eq_true hi))
    (mul_low le_rfl h.reach.1) h₀

end Grid

end PeriodicFronts
