module
public import Solutions.HighRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A shared partition for all pressure orders
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open Residual

def lowP (d : ℝ) (f : Shape) (w : ℝ → ℝ) := min (center d f w) (TrialFlow.project d f w)
def highP (d : ℝ) (f : Shape) (w : ℝ → ℝ) := max (center d f w) (TrialFlow.project d f w)

def First (d : ℝ) (f : Shape) (w : ℝ → ℝ) (l r a : ℝ) :=
  Cell (firstRow d f w) (f.z sLow) ((TrialFlow.trial d f w).Ni^2) l r a

def Third (d : ℝ) (f : Shape) (w : ℝ → ℝ) (l r b : ℝ) :=
  Cell (piece d f w (lowP d f w) (highP d f w)) 1
    ((highP d f w-lowP d f w)*(TrialFlow.trial d f w).Ni) l r b

structure Block (d : ℝ) (f : Shape) (w : ℝ → ℝ) (H l r a b : ℝ) : Prop where
  basic : First d f w l r a
  upper : center d f w < TrialFlow.project d f w → First d f w l r (H*b)
  bill : Third d f w l r b

theorem order (d : ℝ) (f : Shape) (w : ℝ → ℝ) : lowP d f w ≤ highP d f w := min_le_max

variable (h : Zone d f w)
include h

theorem Zone.low_pos : 0 < lowP d f w :=
  lt_min (center_pos h.near h.valid h.speed) (project_pos h.valid h.speed)

theorem Zone.block_merge (hx : x ∈ Icc l r)
    (ha : Block d f w H l x a b) (hb : Block d f w H x r u v) :
    Block d f w H l r (a+u) (b+v) := by
  have hi : IntegrableOn (firstRow d f w) (Ico 0 (f.z sLow)) := first_int h.valid h.speed
  refine ⟨Cell.merge hi hx ha.basic hb.basic,?_,Cell.merge
    (piece_int h.near h.valid h.speed h.low_pos (order d f w)) hx ha.bill hb.bill⟩
  intro hp
  rw [mul_add]
  exact Cell.merge hi hx (ha.upper hp) (hb.upper hp)

omit h in
theorem block_relax (hc : Block d f w H l r a b)
    (hH : 0 ≤ H) (hu : a ≤ u) (hv : b ≤ v) : Block d f w H l r u v := by
  refine ⟨Cell.relax hc.basic (sq_nonneg _) hu,
    fun hp => Cell.relax (hc.upper hp) (sq_nonneg _) (mul_le_mul_of_nonneg_left hv hH),
    Cell.relax hc.bill (mul_nonneg (sub_nonneg.mpr (order d f w)) (Ni_nonneg _ _ _)) hv⟩

end HighZone

end PeriodicFronts
