module
public import Solutions.ObservedCutEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common response bound in the two exterior contributions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedCut
open TrialFlow TraceCost ObservationRate Sweep CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

structure Global (d : ℝ) (f : Shape) (w : ℝ → ℝ) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  point : ∀ ⦃p x : ℝ⦄, 0 < p → x ∈ levels →
    |(TrialFlow.trial d f w).response p x| ≤ J*(TrialFlow.trial d f w).Ni

variable {J : ℝ}

theorem of_family (hf : f.Valid d) (hw : Speed w) (h : Family d f w H 0 C)
    (hj : 554/1000*H+C ≤ J) : Global d f w J :=
  ⟨(add_nonneg (mul_nonneg (by norm_num) h.positive) h.gap).trans hj,
    fun _ _ hp hx => (h.full hf hw hp hx).trans (mul_le_mul_of_nonneg_right hj (Ni_nonneg _ _ _))⟩

theorem of_ceiling (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w) :
    Global d f w (ceiling f) :=
  ⟨ceiling_nonneg _, fun _ _ hp hx => response_ceiling hn hf hw hr hp hx⟩

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hj : Global d f w J)
include hn hf hw hj

theorem change_abs (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    |change d f w p y| ≤ totalChange d f w p y * (J*(TrialFlow.trial d f w).Ni) := by
  rw [change,apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    apply_primitive hf hw hp hy]
  refine cut_difference_abs (end_mem hn hf hw hp).1 (W_short hn hf hw hp hy).1
    (ext_level hf hy) (response_space hf hw hp) ?_
  intro x hx
  rw [← response_eq hf hw hx hp]
  exact hj.point hp hx

theorem edge {D : MeanTrace.Weight}
    (h : ∀ p ∈ uIcc (TrialFlow.project d f w) (press f w (f.z sLow)), 0 < p →
      totalChange d f w p (f.z sLow) * J ≤ D.edge + u) : MeanTrace.Edge d f w D D u := by
  apply MeanTrace.test_edge hf hw hn
  intro p hp h₀
  have ha := change_abs hn hf hw hj h₀ (left_mem_Icc.mpr (hf.level low_band).2.le)
  rw [← mul_assoc] at ha
  exact abs_le'.mp (ha.trans (mul_le_mul_of_nonneg_right (h p hp h₀) (Ni_nonneg d f w)))

end ObservedCut

end PeriodicFronts
