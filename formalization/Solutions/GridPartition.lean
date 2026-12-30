module
public import Solutions.GridPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A partition with smaller cells at the moving edge
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ} {lo hi ht sc cap rate tangent : ℕ}

def node (n i : ℕ) := base - ((n-i)*(n-i)*base)/(n*n)

theorem node_le (n i : ℕ) : node n i ≤ base := Nat.sub_le _ _

theorem node_mono (n : ℕ) (h : i ≤ j) : node n i ≤ node n j := by
  have he := Nat.sub_le_sub_left h n
  exact Nat.sub_le_sub_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul he he))) _

theorem node_start (hn : 0 < n) : node n 0 = 0 := by
  rw [node,Nat.sub_zero,Nat.mul_div_cancel_left _ (Nat.mul_pos hn hn),Nat.sub_self]

theorem node_end (n : ℕ) : node n n = base := by simp [node]

def sum (n : ℕ) (F : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec 0 (fun k t => t + F (node n k) (node n (k+1))) m

theorem sum_step (n m : ℕ) (F : ℕ → ℕ → ℕ) :
    sum n F (m+1) = sum n F m + F (node n m) (node n (m+1)) := rfl

theorem empty (d : ℝ) (f : Shape) (w : ℝ → ℝ) (H : ℝ) : Block d f w H 0 0 0 0 := by
  constructor
  · simp [First,Residual.Cell]
  · intro _
    simp [First,Residual.Cell]
  · simp [Third,Residual.Cell]

theorem partial_sum (h : Limits d f w (val hi) (val ht) (val sc) (val cap) (val rate))
    (hp : 0 < tangent) (hn : 0 < n) (m : ℕ) :
    Block d f w (val ht) 0 (val (node n m))
      (val (sum n (interior hi tangent sc cap rate) m))
      (val (sum n (primitive sc rate) m)) := by
  induction m with
  | zero =>
    rw [node_start hn]
    change Block _ _ _ _ _ (val 0) (val 0) (val 0)
    simp only [zero]
    exact empty _ _ _ _
  | succ m ih =>
    rw [sum_step,sum_step,add,add]
    have hm := node_mono n (Nat.le_succ m)
    exact h.zone.block_merge ⟨nn _,mono hm⟩ ih (panel h hp hm (node_le _ _))

end Grid

end PeriodicFronts
