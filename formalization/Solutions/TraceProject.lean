module
public import Solutions.TraceGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Projection away from the vanishing endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def probe (z x : ℝ) : Test := mix 1 (point x) (-(firstCol z x / distance z)) (point z)

def pair (z x y : ℝ) := gram z (probe z x) (probe z y)

def diag (z x : ℝ) := pair z x x

theorem dist_pos (hz : z ∈ levels) (hp : 0 < z) : 0 < distance z := by
  have h := Reset.distance_inc zero_level hz hp
  exact (Reset.distance_nonneg zero_level).trans_lt h

theorem gram_last (hz : z ∈ levels) (hx : x ∈ Icc 0 z) :
    gram z (point x) (point z) = firstCol z x := by
  rw [gram_point hz hx (right_mem_Icc.mpr hz.1) hx.2]
  simp [tailLog]

theorem col_last (z : ℝ) : firstCol z z = distance z := by simp [firstCol,tailLog]

theorem orthogonal (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) :
    gram z (probe z x) (point z) = 0 := by
  rw [probe,gram_mix hz,gram_last hz hx,gram_last hz (right_mem_Icc.mpr hz.1),
    col_last,neg_mul,div_mul_cancel₀ _ (dist_pos hz hp).ne',one_mul,add_neg_cancel]

theorem read_probe {U : ℝ → ℝ} (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hx : x ∈ Icc 0 z) : read z U (probe z x) = U x := by
  rw [probe,read_mix hu hz,read_point hu hz hx,read_end hu hz he,he]
  ring

theorem pair_comm (z x y : ℝ) : pair z x y = pair z y x := gram_comm _ _ _

theorem diag_nonneg (hz : z ∈ levels) (x : ℝ) : 0 ≤ diag z x := gram_nonneg hz _

theorem pair_eq (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z)
    (h : x ≤ y) :
    pair z x y = firstCol z x + tailLog z y - firstCol z x * firstCol z y / distance z := by
  change gram z (probe z x) (mix 1 (point y) (-(firstCol z y / distance z)) (point z)) = _
  rw [gram_mix_right hz,orthogonal hz hp hx,probe,gram_mix hz,gram_point hz hx hy h,
    gram_comm z (point z),gram_last hz hy]
  ring

theorem diag_eq (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) :
    diag z x = distance x + 2 * tailLog z x - firstCol z x ^ 2 / distance z := by
  rw [diag,pair_eq hz hp hx hx le_rfl]
  unfold firstCol
  ring

theorem eval_square {U : ℝ → ℝ} (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hx : x ∈ Icc 0 z) : U x ^ 2 ≤ cost U z * diag z x := by
  rw [← read_probe hu hz he hx]
  exact read_square hu hz _

end TraceCost

end PeriodicFronts
