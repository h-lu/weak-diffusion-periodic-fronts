module
public import Solutions.TrialSameVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Independence of widths and entropy from extensions beyond the observed domain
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

theorem actual_eq (hy : y ∈ Icc (0:ℝ) 1) :
    actualMass f (1-y) = actualMass g (1-y) := by
  rw [end_actual _ hy,end_actual _ hy]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx =>
    congrArg (_ * ·) (low_eq e (Ico_subset_Ico_left hy.1 hx))

theorem width_eq (d : ℝ) (w : ℝ → ℝ) (hy : y ∈ Icc (0:ℝ) 1) (p : ℝ) :
    (trial d f w).W y p = (trial d g w).W y p := by
  rw [W_eq,W_eq,raw,raw,length_eq e,mass_eq e,actual_eq e hy]

theorem factor_eq (d : ℝ) (w : ℝ → ℝ) (hy : y ∈ levels) (p : ℝ) :
    (trial d f w).factor y p = (trial d g w).factor y p := by
  have he : (trial d f w).z = (trial d g w).z := e.2.2.2 low_band
  rw [Trial.factor,Trial.factor,he,width_eq e d w (level_interval hy)]

theorem H_eq (d : ℝ) (w : ℝ → ℝ) : (trial d f w).H = (trial d g w).H := by
  refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
  rw [energy_eq,energy_eq,center_eq e,h_eq e w hy]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  rw [integrand,integrand,factor_eq e d w hy,velocity_eq e,low_eq e hy]

variable (hf : f.Valid d)
include hf

theorem optWidth_eq (w : ℝ → ℝ) (p : ℝ) (hy : y ≤ 1) :
    optWidth d f w p y = optWidth d g w p y := by
  rw [optWidth,optWidth,width_eq e d w (ext_level hf (project_level hf hy)),e.2.2.2 low_band]

theorem dev_eq (w : ℝ → ℝ) (hy : y ∈ levels) : dev f w y = dev g w y := by
  rw [dev,dev,h_eq e w hy,h_eq e w (hf.level low_band),e.2.2.2 low_band]

theorem signal_eq (w : ℝ → ℝ) : EqOn (signal f w) (signal g w) band := by
  intro s hs
  change dev f w (f.z s) = dev g w (g.z s)
  rw [dev_eq e hf w (hf.level hs),e.2.2.2 hs]

end Transfer

end TrialFlow

end PeriodicFronts
