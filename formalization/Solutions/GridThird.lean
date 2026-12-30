module
public import Solutions.GridPriceFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Certifying the integrated primitive for both projection orders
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

structure Partition where
  width : ℕ
  steps : ℕ

def Partition.ok (K : Partition) (S : Frame) (L : Price) : Bool :=
  decide (0 < K.width ∧ 0 < K.steps) && L.widthOK S K.width

def Partition.value (K : Partition) (L U : Price) (rate : ℕ) :=
  sum K.steps (contribution K.width L.scaled U.scaled rate) K.steps

variable {K : Partition}

theorem Partition.bound (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hc : RationalResponse.Caps d f w a (val rate))
    (hl : L.Bounds f (min (center d f w) (TrialFlow.project d f w)))
    (hu : U.Bounds f (max (center d f w) (TrialFlow.project d f w)))
    (he : K.ok S L = true) : Residual.Bill d f w (val (K.value L U rate)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hn₀,ho⟩,hi⟩ := he
  have hs : Primitive d f w (min (center d f w) (TrialFlow.project d f w))
      (max (center d f w) (TrialFlow.project d f w)) K.width L.scaled U.scaled := by
    refine ⟨lt_min (center_pos hn hf hw) (project_pos hf hw),min_le_max,hl.2,hu.2,hn₀,?_⟩
    intro t ht
    exact price_width h hn hf hw (hl.mono hf ht.1) hi
  have hm := primitive_sum hn hf hw hc hs ho K.steps
  rw [node_end,one] at hm
  exact hm

theorem third_bound (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (hc : RationalResponse.Caps d (G 0) w a (val rate))
    (hl : L.Bounds (G 0) (min (center d (G 0) w) (TrialFlow.project d (G 0) w)))
    (hu : U.Bounds (G 0) (max (center d (G 0) w) (TrialFlow.project d (G 0) w)))
    (he : K.ok S L = true)
    (hj : |TrialFlow.project d (G 0) w-center d (G 0) w| ≤
      k*(TrialFlow.trial d (G 0) w).No) :
    let b := TrialFlow.trial d (G 0) w
    b.third ≤ (val (K.value L U rate)*k)*b.Ni*b.No :=
  Residual.charge hp.near (hp.occurs.1 0) hp.speed
    (Partition.bound h hp.near (hp.occurs.1 0) hp.speed hc hl hu he) (nn _) hj

end Grid

end PeriodicFronts
