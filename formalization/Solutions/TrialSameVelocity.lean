module
public import Solutions.TrialSampleIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Invariance of the fixed trial velocities and central pressure under SameShape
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

theorem h_eq (w : ℝ → ℝ) : EqOn (press f w) (press g w) levels :=
  fun _ hx => congrArg (width * ·) (e.mean w hx)

theorem grad_eq (w : ℝ → ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (press f w) x = deriv (press g w) x :=
  ((h_eq e w).mono Ioo_subset_Ico_self).deriv isOpen_Ioo hx

theorem low_eq : EqOn (low f) (low g) levels := by
  intro x hx
  rw [low,low,Shape.vel,Shape.vel,e.2.1 hx,e.2.2.1 low_band]

theorem disp_eq : EqOn (disp f) (disp g) band := by
  intro s hs
  rw [disp,disp,e.2.2.1 hs,e.2.2.1 low_band]

theorem average_eq (w : ℝ → ℝ) {U V : ℝ → ℝ} (he : EqOn U V band) :
    avg f w U = avg g w V := by
  rw [avg,avg,e.duration,total,total]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun _ hs => by
    rw [e.jac hs,he hs]

theorem mean_eq (w : ℝ → ℝ) : mean f w = mean g w := by
  funext b v
  exact average_eq e w fun _ hs => by rw [recip,recip,disp_eq e hs]

theorem inverse_eq (w : ℝ → ℝ) : inverse f w = inverse g w := by
  funext b
  rw [inverse,inverse,mean_eq e]

theorem velocity_eq (w : ℝ → ℝ) : velocity f w = velocity g w := by
  funext x p
  rw [velocity,velocity,inverse_eq e]

theorem mass_eq (w : ℝ → ℝ) : mass f w = mass g w := by
  unfold mass shell
  rw [inverse_eq e]

theorem length_eq (w : ℝ → ℝ) : lengthAt f w = lengthAt g w := by
  unfold lengthAt
  rw [mass_eq e]

theorem center_eq (d : ℝ) (w : ℝ → ℝ) : center d f w = center d g w := by
  unfold center amount content cross
  rw [velocity_eq e,length_eq e]

end Transfer

end TrialFlow

end PeriodicFronts
