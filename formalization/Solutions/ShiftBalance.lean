module
public import Solutions.ShiftRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint calibration of the inner drive and the exterior gradient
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

def joinCost (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  ∫ p in center d f w..CenterLaw.base f w, endPrice d f w p

def tailDrive (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  termDiff d f w y + corrDiff d f w y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem join_ratio :
    ∃ p ∈ uIcc (center d f w) (CenterLaw.base f w), 0 < p ∧
      CenterLaw.join d f w = ratio d f w p * joinCost d f w :=
  integral_proportion (CenterLaw.full_cont hn hf hw) (end_price_cont hn hf hw)
    (fun _ hp => end_price_pos hn hf hw hp) (center_pos hn hf hw) (CenterLaw.base_pos hf hw)

theorem join_eval :
    joinCost d f w = -(CenterLaw.base f w * optValue d f w (CenterLaw.base f w) 1) := by
  have hj := right_mem_Icc.mpr (hf.level low_band).2.le
  have hh := pos_interval (center_pos hn hf hw) (CenterLaw.base_pos hf hw)
  have hd (p : ℝ) (hp : p ∈ uIcc (center d f w) (CenterLaw.base f w)) :
      HasDerivAt (fun q => -(q * optValue d f w q 1)) (endPrice d f w p) p :=
    ((opt_deriv hn hf hw (hh hp) hj).neg).congr_deriv (neg_neg _)
  rw [joinCost,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((end_price_cont hn hf hw).mono hh).intervalIntegrable,opt_center hn hf hw,
    mul_zero,neg_zero,sub_zero]

variable (hr : Regular f w)
include hr

theorem tail_drive_int :
    IntegrableOn (fun y => tailDrive d f w y * deriv (press f w) y) (Ico (f.z sLow) 1) := by
  simp_rw [tailDrive,add_mul]
  exact (term_int hn hf hw hr).add (corr_int hn hf hw hr)

theorem balance :
    (∫ x in Ico 0 (f.z sLow), drive f w x) +
      (∫ y in Ico (f.z sLow) 1, tailDrive d f w y * deriv (press f w) y) +
      joinCost d f w = 0 := by
  simp_rw [tailDrive,add_mul]
  rw [integral_add (term_int hn hf hw hr) (corr_int hn hf hw hr),
    path_integral hn hf hw hr,drive_integral hn hf hw,join_eval hn hf hw,
    pathValue,gapValue,CenterLaw.base]
  ring

end ShiftMode

end PeriodicFronts
