module
public import Solutions.TrialCancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the response after cancellation, including the edge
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


theorem signal_cont (hf : f.Valid d) (hw : Speed w) : ContinuousOn (signal f w) band :=
  ((press_cont hf hw).comp hf.1.2.2.2.2.2.1 (fun _ hs => hf.level hs)).sub continuousOn_const

theorem sample_signal (h : SampleLimit A W k M G) (hw : Speed w) :
    ContinuousOn (fun u : ℝ × ℝ => signal (G u.1) w u.2) (plane band) :=
  (continuousOn_const.mul (observed_joint h hw)).sub
    (continuousOn_const.mul (lift_first
      (at_index (F := fun t => observed (G t) w) (observed_joint h hw) low_band) band))

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {S : Set E}
  {P Y L : E → ℝ}

theorem lift_plane {F : ST} {I : Set ℝ} (hc : ContinuousOn (Function.uncurry F) (plane I))
    (hL : ContinuousOn L S) :
    ContinuousOn (fun u : E × ℝ => F (L u.1) u.2) (S ×ˢ I) :=
  hc.comp ((lift_first hL I).prodMk continuous_snd.continuousOn)
    (fun _ hu => ⟨mem_univ _,hu.2⟩)

namespace Curve
variable (h : Curve d w G) (hL : ContinuousOn L S) (hY : ContinuousOn Y S)
  (hP : ContinuousOn P S) (hy : ∀ e ∈ S, Y e ∈ Icc (0:ℝ) 1) (hp : ∀ e ∈ S, 0 < P e)
include h hL hY hP hy hp

theorem solution :
    ContinuousOn (fun u : E × ℝ => solvedQ (G (L u.1)) w (Y u.1) (P u.1) u.2) (S ×ˢ band) :=
  h.reciprocal hL hY (h.inv hL hY hP hy hp) (fun _ he => (hy _ he).1)
    (fun _ he => (solve (h.valid _) h.speed (hy _ he) (hp _ he)).1)

theorem tilt_cont :
    ContinuousOn (fun e => tilt (G (L e)) w (Y e) (P e)) S :=
  h.averaged (F := fun e s => disp (G (L e)) s * solvedQ (G (L e)) w (Y e) (P e) s)
    hL ((h.shifted hL).mul (h.solution hL hY hP hy hp))

theorem square_cont :
    ContinuousOn (fun e => sqMean (G (L e)) w (Y e) (inverse (G (L e)) w (Y e) (P e))) S :=
  h.averaged (F := fun e s => solvedQ (G (L e)) w (Y e) (P e) s ^ 2)
    hL ((h.solution hL hY hP hy hp).pow 2)

theorem centered :
    ContinuousOn (fun u : E × ℝ => centeredQ (G (L u.1)) w (Y u.1) (P u.1) u.2) (S ×ˢ band) :=
  ((lift_first (h.tilt_cont hL hY hP hy hp) band).sub
    ((lift_first hP band).mul (h.shifted hL))).mul (h.solution hL hY hP hy hp)

theorem action (hs : ContinuousOn (fun u : ℝ × ℝ => signal (G u.1) w u.2) (plane band)) :
    ContinuousOn (fun e => responseAt (G (L e)) w (Y e) (P e)) S := by
  have hc : ContinuousOn (fun u : E × ℝ => signal (G (L u.1)) w u.2) (S ×ˢ band) :=
    lift_plane (F := fun t => signal (G t) w) hs hL
  exact (signed_cont (F := fun e s => centeredQ (G (L e)) w (Y e) (P e) s *
    signal (G (L e)) w s) h.speed ((h.centered hL hY hP hy hp).mul hc)).div
      ((h.square_cont hL hY hP hy hp).mul ((h.travel.comp_continuousOn hL).div_const _))
      (fun _ he => (sqNorm_pos (h.valid _) h.speed (hy _ he) (hp _ he)).ne')

end Curve

theorem response_cont (hf : f.Valid d) (hw : Speed w)
    (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (fun e => response f w (P e) (Y e)) S :=
  (constant_curve hf hw).action (L := fun _ => 0) continuousOn_const
    (B_cont.comp_continuousOn hY) hP (fun _ he => B_closed (hy _ he)) hp
    ((signal_cont hf hw).comp continuous_snd.continuousOn fun _ hu => hu.2)

theorem response_time (h : SampleLimit A W k M G) (hw : Speed w)
    (hL : ContinuousOn L S) (hP : ContinuousOn P S) (hY : ContinuousOn Y S)
    (hp : ∀ e ∈ S, 0 < P e) (hy : ∀ e ∈ S, Y e ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (fun e => response (G (L e)) w (P e) (Y e)) S :=
  (sample_curve h hw).action hL (B_cont.comp_continuousOn hY) hP
    (fun _ he => B_closed (hy _ he)) hp (sample_signal h hw)

end TrialFlow

end PeriodicFronts
