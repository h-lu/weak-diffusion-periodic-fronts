module
public import Solutions.GridPrimitivePanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Adding the primitive bounds over a clipped spatial partition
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

structure Primitive (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p q : ℝ)
    (n n₁ n₂ : ℕ) : Prop where
  start : 0 < p
  order : p ≤ q
  left : val n₁ ≤ p*Sweep.reach f
  right : val n₂ ≤ q*Sweep.reach f
  positive : 0 < n
  width : ∀ t ∈ Icc p q, val n ≤ CutCost.widthEnd d f w t

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
variable (hc : RationalResponse.Caps d f w a (val rate))
variable (h : Primitive d f w p q n n₁ n₂)
include hn hf hw hc h

theorem primitive_panel (hi : i ≤ j) (hj : j ≤ base) :
    Residual.Cell (Residual.piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni)
      (val i) (val j) (val (contribution n n₁ n₂ rate i j)) := by
  refine Residual.third_box hn hf hw hc h.start h.order (pos h.positive) h.width
    (mono hi) (closed hj).2 (nn (radial n₁ j)) (nn (radial n₂ j)) ?_ ?_
    (contribution_bound hi hj h.positive _ _ _)
  · exact fun _ hy he => (radial_down n₁ hj).trans
      (Residual.compare_end hy he (nn _) h.left)
  exact fun _ hy he => (radial_down n₂ hj).trans
    (Residual.compare_end hy he (nn _) h.right)

theorem primitive_sum (ho : 0 < o) (j : ℕ) :
    Residual.Cell (Residual.piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni)
      0 (val (node o j)) (val (sum o (contribution n n₁ n₂ rate) j)) := by
  induction j with
  | zero =>
    rw [node_start ho]
    change Residual.Cell _ _ _ _ (val 0) (val 0)
    simp [Residual.Cell]
  | succ j ih =>
    rw [sum_step,add]
    have ht := node_mono o (Nat.le_succ j)
    exact Residual.Cell.merge (Residual.piece_int hn hf hw h.start h.order)
      ⟨nn _,mono ht⟩ ih (primitive_panel hn hf hw hc h ht (node_le o (j+1)))

end Grid

end PeriodicFronts
