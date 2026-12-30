module
public import Solutions.ShiftJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Removing the common displacement from the clipped response
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

def slope (f : Shape) (w : ℝ → ℝ) := high f w / Sweep.reach f

def reduced (f : Shape) (w : ℝ → ℝ) (p x : ℝ) :=
  TrialFlow.response f w p x - slope f w * extended f w p x

def reducedTerm (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  CutCost.applyCut ((TrialFlow.trial d f w).W y p) (reduced f w p) y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw

theorem reduced_cont (hp : 0 < p) : ContinuousOn (reduced f w p) (Icc (0:ℝ) 1) :=
  (response_space hf hw hp).sub (continuousOn_const.mul (extended_space hf hw hp))

theorem reduced_eq (hp : 0 < p) (hx : x ∈ levels) :
    reduced f w p x = residual f w p x := by
  rw [reduced,← response_eq hf hw hx hp,extended_eq hf hw hx hp,residual_eq hf hw hx hp,slope]

theorem reduced_term_eq (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    reducedTerm d f w p y =
      (TrialFlow.trial d f w).primitive p y - slope f w*term d f w p y := by
  have hj := ext_level hf hy
  let l := (TrialFlow.trial d f w).W y p
  have hi := CutCost.on_interval (CutCost.continuous_cut l (response_space hf hw hp))
    le_rfl hj.2 hj.1
  have hk := CutCost.on_interval (CutCost.continuous_cut l
    (continuousOn_const (c := slope f w) |>.mul (extended_space hf hw hp))) le_rfl hj.2 hj.1
  rw [reducedTerm,CutCost.apply_primitive hf hw hp hy]
  change CutCost.applyCut l (reduced f w p) y = CutCost.applyCut l (TrialFlow.response f w p) y -
    slope f w * CutCost.applyCut l (extended f w p) y
  rw [← CutCost.apply_scale]
  simp only [CutCost.applyCut,reduced,mul_sub]
  exact intervalIntegral.integral_sub hi hk

include hn hr

theorem reduced_abs (hp : 0 < p) (hx : x ∈ levels) :
    |reduced f w p x| ≤ remainderCap f * (TrialFlow.trial d f w).Ni := by
  rw [reduced_eq hf hw hp hx]
  exact residual_cap hn hf hw hr hp hx

theorem reduced_one (hp : 0 < p) :
    |reducedTerm d f w p 1| ≤ (1-CutCost.widthEnd d f w p/2) *
      (remainderCap f * (TrialFlow.trial d f w).Ni) :=
  CutCost.full_abs (CutCost.end_mem hn hf hw hp) (reduced_cont hf hw hp)
    (fun _ hx => reduced_abs hn hf hw hr hp hx)

theorem reduced_change (hy : y ∈ Ico (f.z sLow) 1) :
    |diffPrim d f w y - slope f w * termDiff d f w y| ≤
      CutCost.totalChange d f w (press f w y) y *
        (remainderCap f * (TrialFlow.trial d f w).Ni) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  have hj := Ico_subset_Icc_self hy
  have he : |reducedTerm d f w (press f w y) 1 - reducedTerm d f w (press f w y) y| ≤
      CutCost.totalChange d f w (press f w y) y *
        (remainderCap f * (TrialFlow.trial d f w).Ni) :=
    CutCost.cut_difference_abs (CutCost.end_mem hn hf hw hp).1 (W_bounds hn hf hw hp hj).1
      (ext_level hf hj) (reduced_cont hf hw hp) (fun _ hx => reduced_abs hn hf hw hr hp hx)
  rw [reduced_term_eq hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    reduced_term_eq hf hw hp hj,sub_sub_sub_comm,← mul_sub] at he
  exact he

end ShiftMode

end PeriodicFronts
