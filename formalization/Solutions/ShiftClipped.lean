module
public import Solutions.ShiftEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrability and joint continuity for the clipped displacement integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def clippedLine (f : Shape) (w : ℝ → ℝ) (p l x : ℝ) :=
  cutWeight l x * extended f w p x

def lineIntegral (f : Shape) (w : ℝ → ℝ) (p l y : ℝ) :=
  ∫ x in (0:ℝ)..y, clippedLine f w p l x

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem extended_space (hp : 0 < p) :
    ContinuousOn (extended f w p) (Icc (0:ℝ) 1) :=
  extended_cont hf hw continuousOn_const continuousOn_id (fun _ _ => hp) (fun _ hx => hx)

theorem clipped_int (hp : 0 < p) (l : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    IntegrableOn (clippedLine f w p l) (Ico 0 y) :=
  (((cutWeight_cont l).continuousOn.mul (extended_space hf hw hp)).integrableOn_compact
    isCompact_Icc).mono_set ((inside_closed hy).trans Ico_subset_Icc_self)

theorem extended_bounds (hp : 0 < p) (hx : x ∈ levels) :
    extended f w p x ∈ Icc 0 (52191/100000 * Sweep.reach f) := by
  have hv := dilation_bounds hf hw hx hp
  rw [extended_eq hf hw hx hp]
  exact ⟨by simpa only [zero_mul] using (le_div_iff₀ (reach_pos hf)).mp hv.1,
    (div_le_iff₀ (reach_pos hf)).mp hv.2⟩

theorem clipped_abs (hp : 0 < p) (hl : 0 < l) (hx : x ∈ levels) :
    |clippedLine f w p l x| ≤ 52191/100000 * Sweep.reach f := by
  have hb := cutWeight_mem hl hx.2.le
  have hi := extended_bounds hf hw hp hx
  rw [clippedLine,abs_of_nonneg (mul_nonneg hb.1 hi.1)]
  exact (mul_le_of_le_one_left hi.1 hb.2).trans hi.2

theorem line_cont (hP : ContinuousOn P S) (hL : ContinuousOn L S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hl : ∀ e ∈ S, 0 < L e) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun e => lineIntegral f w (P e) (L e) (Y e)) S := by
  let I := Icc (0:ℝ) 1
  refine param_primitive (I := I) (F := fun e => clippedLine f w (P e) (L e)) hY
    (fun _ he => uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (hy _ he)) ?_
  have hc := extended_cont hf hw (lift_first hP I) continuous_snd.continuousOn
    (fun _ h => hp _ h.1) (fun _ h => h.2)
  exact (continuousOn_const.inf ((continuousOn_const.sub continuous_snd.continuousOn).div
    (lift_first hL I) (fun _ h => (hl _ h.1).ne'))).mul hc

end ShiftMode

end PeriodicFronts
