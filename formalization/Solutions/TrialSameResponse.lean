module
public import Solutions.TrialSameEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized response is invariant on all trial parameters
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

namespace Transfer
variable (e : SameShape f g)
include e

theorem solved_eq (w : ℝ → ℝ) (b p : ℝ) :
    EqOn (solvedQ f w b p) (solvedQ g w b p) band := by
  intro s hs
  rw [solvedQ,solvedQ,inverse_eq e,recip,recip,disp_eq e hs]

theorem tilt_eq (w : ℝ → ℝ) (b p : ℝ) : tilt f w b p = tilt g w b p :=
  average_eq e w fun _ hs => by rw [disp_eq e hs,solved_eq e w b p hs]

theorem norm_eq (w : ℝ → ℝ) (b p : ℝ) : sqNorm f w b p = sqNorm g w b p := by
  rw [sqNorm,sqNorm,e.duration]
  congr 1
  exact average_eq e w (U := fun s => solvedQ f w b p s ^ 2)
    (V := fun s => solvedQ g w b p s ^ 2) (fun _ hs => congrArg (· ^ 2) (solved_eq e w b p hs))

theorem response_eq (hf : f.Valid d) (w : ℝ → ℝ) : response f w = response g w := by
  funext p x
  rw [response,response,responseAt,responseAt,norm_eq e]
  congr 1
  apply form_congr
  intro s hs
  dsimp only
  rw [centeredQ,centeredQ,tilt_eq e,disp_eq e hs,solved_eq e w _ _ hs,signal_eq e hf w hs]

theorem accumulated_eq (hf : f.Valid d) (w : ℝ → ℝ) :
    accumulated f w = accumulated g w := by
  unfold accumulated weighted
  rw [response_eq e hf]

end Transfer

end TrialFlow

end PeriodicFronts
