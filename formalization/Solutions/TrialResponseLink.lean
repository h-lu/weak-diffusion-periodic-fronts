module
public import Solutions.TrialPayoffJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A pressure primitive for the projected interior response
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

def link (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  (trial d f w).primitive p 1 - innerResponse f w p y

def linkIntegral (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  ∫ p in project d f w..press f w y, link d f w y p

def firstRow (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y : ℝ) :=
  ∫ p in project d f w..press f w y, (trial d f w).response p y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem innerResponse_cont :
    ContinuousOn (fun u : ℝ × ℝ => innerResponse f w u.2 u.1) (levels ×ˢ Ioi 0) := by
  let I := Icc (0:ℝ) 1
  refine param_primitive (S := levels ×ˢ Ioi 0) (L := Prod.fst)
    (F := fun u => response f w u.2) (I := I) continuous_fst.continuousOn
    (fun _ hu => uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) (level_interval hu.1)) ?_
  exact response_cont hf hw continuous_fst.snd.continuousOn continuous_snd.continuousOn
    (fun _ hu => hu.1.2) (fun _ hu => closed_mem hu.2)

theorem link_deriv (hy : y ∈ Ioo (0:ℝ) 1) (hp : 0 < p) :
    HasDerivAt (fun x => link d f w x p) (-(trial d f w).response p y) y := by
  rw [response_eq hf hw (Ioo_subset_Ico_self hy) hp]
  exact (primitive_deriv ((response_space hf hw hp).mono Ico_subset_Icc_self) hy).const_sub _

include hn

theorem link_cont :
    ContinuousOn (Function.uncurry (link d f w)) (levels ×ˢ Ioi (0:ℝ)) :=
  ((primitive_p hf hw hn (right_mem_Icc.mpr (hf.level low_band).2.le)).comp
    (s := levels ×ˢ Ioi (0:ℝ)) continuous_snd.continuousOn (fun _ he => he.2)).sub
    (innerResponse_cont hf hw)

theorem linkIntegral_cont : ContinuousOn (linkIntegral d f w) levels :=
  moving_integral_cont (project_pos hf hw) (link_cont hn hf hw) (press_cont hf hw)
    (fun _ hx => press_pos hf hw hx)

theorem linkIntegral_deriv (hr : Regular f w) (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (linkIntegral d f w)
      (link d f w y (press f w y)*deriv (press f w) y - firstRow d f w y) y := by
  have hi : Ioo (0:ℝ) 1 ⊆ levels := Ioo_subset_Ico_self
  have hs : ContinuousOn (fun u : ℝ × ℝ => (trial d f w).response u.2 u.1)
      (Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) :=
    response_actual hf hw continuous_snd.continuousOn continuous_fst.continuousOn
      (fun _ hu => hu.2) (fun _ hu => hi hu.1)
  refine (moving_pressure (F := link d f w) (D := fun x p => -(trial d f w).response p x)
    isOpen_Ioo ordConnected_Ioo hy (project_pos hf hw)
    (fun _ hx => at_section (link_cont hn hf hw) (hi hx)) hs.neg
    (fun _ hx _ hp => link_deriv hf hw hx hp) ((press_cont hf hw).mono hi)
    (fun _ hx => press_pos hf hw (hi hx)) (hr.pressure_at hy)).congr_deriv ?_
  rw [intervalIntegral.integral_neg,firstRow]
  ring

end TrialFlow

end PeriodicFronts
