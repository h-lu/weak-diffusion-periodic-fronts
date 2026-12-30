module
public import Solutions.AnchorBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided bounds after clipping and taking differences of the outer primitives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace AnchorError
open Stationary Green TrialFlow Sweep TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ}

def forward (f : Shape) (w : ℝ → ℝ) := upper (ShiftMode.high f w) (gradSize f w)
def backward (f : Shape) (w : ℝ → ℝ) := upper (-ShiftMode.high f w) (gradSize f w)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem response_signed (hp : 0 < p) (hx : x ∈ levels) :
    TrialFlow.response f w p x ≤ forward f w ∧ -(TrialFlow.response f w p x) ≤ backward f w := by
  rw [← response_eq hf hw hx hp]
  have hs := (response_fits hn hf hw hr hp hx).signed
  exact ⟨hs.2,neg_le.mp hs.1⟩

theorem full_signed (hp : 0 < p) :
    CenterLaw.full d f w p ≤ (1-CutCost.widthEnd d f w p/2) * forward f w ∧
    -CenterLaw.full d f w p ≤ (1-CutCost.widthEnd d f w p/2) * backward f w := by
  rw [CenterLaw.full,CutCost.apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le)]
  have hc := response_space hf hw hp
  have hl := CutCost.end_mem hn hf hw hp
  refine ⟨CutCost.full_upper hl hc (fun _ hx => (response_signed hn hf hw hr hp hx).1),?_⟩
  rw [← CutCost.apply_neg]
  exact CutCost.full_upper hl hc.neg (fun _ hx => (response_signed hn hf hw hr hp hx).2)

theorem change_signed (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    let l := CutCost.widthEnd d f w p
    let u := (TrialFlow.trial d f w).W y p
    CutCost.change d f w p y ≤
      CutCost.gain l u y * forward f w + CutCost.loss l u y * backward f w ∧
    -CutCost.change d f w p y ≤
      CutCost.gain l u y * backward f w + CutCost.loss l u y * forward f w := by
  dsimp only
  rw [CutCost.change,CutCost.apply_primitive hf hw hp (right_mem_Icc.mpr (hf.level low_band).2.le),
    CutCost.apply_primitive hf hw hp hy]
  have hl := (CutCost.end_mem hn hf hw hp).1
  have hu := (W_bounds hn hf hw hp hy).1
  have hc := response_space hf hw hp
  have h₁ := fun x hx => (response_signed hn hf hw hr hp (x := x) hx).1
  have h₂ := fun x hx => (response_signed hn hf hw hr hp (x := x) hx).2
  refine ⟨CutCost.cut_difference hl hu (ext_level hf hy) hc h₁ h₂,?_⟩
  rw [neg_sub,← neg_sub_neg,← CutCost.apply_neg,← CutCost.apply_neg]
  exact CutCost.cut_difference hl hu (ext_level hf hy) hc.neg h₂
    (fun x hx => by simp only [Pi.neg_apply,neg_neg]; exact h₁ x hx)

end AnchorError

end PeriodicFronts
