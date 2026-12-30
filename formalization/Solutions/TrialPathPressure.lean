module
public import Solutions.TrialCutSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of pressure, deviation and pressure gradient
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

variable {E : Type} [TopologicalSpace E] {S : Set E}
  {P Y L R : E → ℝ}

variable (h : SampleLimit A W k M G) (hw : Speed w) (hR : ContinuousOn R S)
include h hR

theorem path_z : ContinuousOn (fun e => (path G (R e)).z sLow) S :=
  (Moving.crossing_cont h low_band).comp_continuousOn (scale_cont.comp_continuousOn hR)

theorem path_low (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => low (path G (R e)) (Y e)) S := by
  have hc := scale_cont.comp_continuousOn hR
  have hu : ContinuousOn (fun e => (path G (R e)).u (Y e)) S :=
    (h.smooth.jets 0).continuousOn.comp (hc.prodMk hY)
      (fun _ he => ⟨mem_univ _,levels_open (hy _ he)⟩)
  exact (hu.add ((shift_cont h low_band).comp_continuousOn hc)).div_const _

include hw

theorem path_press (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => press (path G (R e)) w (Y e)) S :=
  by
    have hm := (mean_joint h hw).comp ((scale_cont.comp_continuousOn hR).prodMk hY)
      fun _ he => ⟨mem_univ _,hy _ he⟩
    simpa only [path,press,Function.comp_def,Pi.mul_apply] using!
      (continuousOn_const (c := width)).mul hm

theorem path_dev (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => dev (path G (R e)) w (Y e)) S :=
  (path_press h hw hR hY hy).sub (path_press h hw hR (path_z h hR)
    fun _ _ => (h.valid _).level low_band)

theorem path_grad (hY : ContinuousOn Y S) (hy : ∀ e ∈ S, Y e ∈ levels) :
    ContinuousOn (fun e => deriv (press (path G (R e)) w) (Y e)) S := by
  have hc := (scale_cont.comp_continuousOn hR).prodMk hY
  have hm := (mean_joint h hw).comp hc fun _ he => ⟨mem_univ _,hy _ he⟩
  have hi := (moment_joint h hw 2).comp hc fun _ he => ⟨mem_univ _,levels_open (hy _ he)⟩
  have hu := (Trajectory.derivative_joint h).comp hc fun _ he => ⟨mem_univ _,levels_open (hy _ he)⟩
  have hb := B_cont.comp_continuousOn hY
  refine ((continuousOn_const (c := width) |>.mul
    (((continuousOn_const (c := (2:ℝ)) |>.mul hY).mul hm).sub (hi.mul hu))).div hb
    (fun _ he => (B_pos (levels_open (hy _ he))).ne')).congr ?_
  intro e he
  exact (eq_div_iff (B_pos (levels_open (hy _ he))).ne').mpr
    ((mul_comm _ _).trans (press_grad (h.valid _) (h.readout _).regular hw (hy _ he)))

end TrialFlow

end PeriodicFronts
