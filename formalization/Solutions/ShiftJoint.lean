module
public import Solutions.ShiftBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A single projection of the two responses using the calibrated ratio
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

def inside (d : ℝ) (f : Shape) (w : ℝ → ℝ) (r x : ℝ) :=
  CenterLaw.direct d f w x - r*drive f w x

def outside (d : ℝ) (f : Shape) (w : ℝ → ℝ) (r y : ℝ) :=
  diffPrim d f w y - r*tailDrive d f w y

def contribution (d : ℝ) (f : Shape) (w : ℝ → ℝ) (r : ℝ) :=
  (∫ x in Ico 0 (f.z sLow), inside d f w r x) +
  ∫ y in Ico (f.z sLow) 1, outside d f w r y * deriv (press f w) y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
include hf hw

theorem inside_int (r : ℝ) : IntegrableOn (inside d f w r) (Ico 0 (f.z sLow)) :=
  (CenterLaw.direct_int hf hw).sub ((drive_int hf hw).const_mul _)

theorem inside_secant (r : ℝ) (hx : x ∈ levels) :
    ∃ p ∈ uIcc (CenterLaw.base f w) (press f w x), 0 < p ∧
      inside d f w r x = dev f w x *
        ((high f w - r*Sweep.reach f) * takeUp f w x (CenterLaw.base f w) (press f w x)
          - r * low f x + residual f w p x) := by
  obtain ⟨p,hp,h₀,he⟩ := slice_secant hf hw hx (CenterLaw.base_pos hf hw) (press_pos hf hw hx)
  refine ⟨p,hp,h₀,?_⟩
  rw [inside,CenterLaw.direct,he,drive_eq hf hw hx,load,
    show press f w x - CenterLaw.base f w = dev f w x from rfl]
  ring

include hn hr

theorem outside_int (r : ℝ) :
    IntegrableOn (fun y => outside d f w r y * deriv (press f w) y) (Ico (f.z sLow) 1) := by
  simp_rw [outside,sub_mul,mul_assoc]
  exact (fourth_int hn hf hw hr).sub ((tail_drive_int hn hf hw hr).const_mul _)

theorem contribute (r : ℝ) :
    contribution d f w r =
      (∫ x in Ico 0 (f.z sLow), CenterLaw.direct d f w x) +
      (TrialFlow.trial d f w).fourth + r * joinCost d f w := by
  simp_rw [contribution,inside,outside,sub_mul,mul_assoc]
  rw [integral_sub (CenterLaw.direct_int hf hw) ((drive_int hf hw).const_mul _),
    integral_const_mul,integral_sub (fourth_int hn hf hw hr)
    ((tail_drive_int hn hf hw hr).const_mul _),integral_const_mul]
  have he : (TrialFlow.trial d f w).fourth =
      ∫ y in Ico (f.z sLow) 1, diffPrim d f w y * deriv (press f w) y := rfl
  rw [he]
  linarith only [congrArg (fun t => r*t) (balance hn hf hw hr)]

theorem joint :
    ∃ p ∈ uIcc (center d f w) (CenterLaw.base f w), 0 < p ∧
      (TrialFlow.trial d f w).first + (TrialFlow.trial d f w).second +
      (TrialFlow.trial d f w).third + (TrialFlow.trial d f w).fourth =
        contribution d f w (ratio d f w p) := by
  obtain ⟨p,hp,h₀,he⟩ := join_ratio hn hf hw
  refine ⟨p,hp,h₀,?_⟩
  rw [CenterLaw.interior_sum hn hf hw,he,contribute hn hf hw hr]
  ring

end ShiftMode

end PeriodicFronts
