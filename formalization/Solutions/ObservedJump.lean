module
public import Solutions.ObservedBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed interval widths at the interface and at the terminal cut
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservedMean
open TrialFlow TraceCost AnchorError CenterLaw
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem crossed (h₁ : r ≤ a*u+b*v) (h₂ : -r ≤ a*v+b*u) (m : ℝ) :
    2*(m*r) ≤ (u-v)*(a-b)*m + (u+v)*(a+b)*|m| := by
  linarith only [signs h₁ h₂ m]

theorem gain_loss (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ levels) :
    CutCost.gain l (1-z) z - CutCost.loss l (1-z) z = 1-z-l/2 := by
  rcases le_total l (1-z) with h|h
  · rw [(CutCost.interface_left hl hz h).1,(CutCost.interface_left hl hz h).2,sub_zero]
  rw [(CutCost.interface_right hl hz h).1,(CutCost.interface_right hl hz h).2]
  have hp := hl.1
  field_simp
  ring

def jumpCost (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p m : ℝ) :=
  bandDiff f w * (1-f.z sLow-CutCost.widthEnd d f w p/2) * m +
    bandSum f w * CutCost.totalChange d f w p (f.z sLow) * |m|

def joinCost (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p m : ℝ) :=
  (1-CutCost.widthEnd d f w p/2) * (bandDiff f w*m + bandSum f w*|m|)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hn hf hw hr

theorem jump_le (hp : 0 < p) (m : ℝ) :
    2*(m * jump d f w p) ≤ jumpCost d f w p m := by
  have hs := change_signed hn hf hw hr hp (left_mem_Icc.mpr (hf.level low_band).2.le)
  dsimp only at hs
  rw [CutCost.W_edge hn hf hw hp] at hs
  have ht := crossed hs.1 hs.2 m
  rw [gain_loss (CutCost.end_mem hn hf hw hp) (hf.level low_band)] at ht
  rw [jumpCost,CutCost.totalChange,CutCost.W_edge hn hf hw hp]
  exact ht

theorem join_le (hp : 0 < p) (m : ℝ) :
    2*(m * full d f w p) ≤ joinCost d f w p m := by
  have hs := full_signed hn hf hw hr hp
  rw [joinCost,bandSum,bandDiff]
  linarith only [signs hs.1 hs.2 m]

end ObservedMean

end PeriodicFronts
