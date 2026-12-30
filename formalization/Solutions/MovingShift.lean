module
public import Solutions.MovingEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The time derivative of every shift in the observation band
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Moving
open Radial
variable {d k m M s t x y z u v a b c l r τ : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem upper (hf : f.Valid d) (hg : g.Valid d) (hs : s ∈ band) :
    g.r s - f.r s ≤ -g.M (f.z s) - -f.M (f.z s) := by
  have hb := (hg.2.2 _ hs _ (hf.level hs)).2.1
  rw [← hf.active hs,sub_le_sub_iff_right] at hb
  linarith only [le_of_mul_le_mul_left hb (B_pos (levels_open (hf.level hs)))]

def observed (f : Shape) (w : ℝ → ℝ) (s : ℝ) := f.mean w (f.z s)

def shiftRate (f : Shape) (w : ℝ → ℝ) (s : ℝ) :=
  2 * (f.mean w 0 - observed f w s)

variable (h : SampleLimit A W k M G) (hl : floorS d < sLow) (hw : Speed w)
include h

theorem crossing_cont (hs : s ∈ band) :
    Continuous (fun t => (G t).z s) :=
  time_section (F := fun t => (G t).z) (Trajectory.observation h).snd hs

theorem shift_cont (hs : s ∈ band) :
    Continuous (fun t => (G t).r s) :=
  time_section (F := fun t => (G t).r) (Trajectory.observation h).fst hs

include hw

theorem observed_joint :
    ContinuousOn (fun p : ℝ × ℝ => observed (G p.1) w p.2) (plane band) :=
  (mean_joint h hw).comp (continuous_fst.continuousOn.prodMk (Trajectory.observation h).snd)
    fun _ hp => ⟨mem_univ _,(h.valid _).level hp.2⟩

theorem shiftRate_joint :
    ContinuousOn (fun p : ℝ × ℝ => shiftRate (G p.1) w p.2) (plane band) :=
  continuousOn_const.mul
    (((Trajectory.center_cont h hw).comp continuous_fst).continuousOn.sub (observed_joint h hw))

include hl

theorem shift_time (hs : s ∈ band) (t : ℝ) :
    HasDerivAt (fun u => (G u).r s) (shiftRate (G t) w s) t := by
  refine envelope (F := fun t x => -(G t).M x)
    (D := fun t x => 2 * ((G t).mean w 0 - (G t).mean w x))
    (S := levels) ?_ ?_ (crossing_cont h hs) (fun _ => (h.valid _).level hs)
    (fun _ _ => upper (h.valid _) (h.valid _) hs) t
  · intro u x hx
    exact (((h.averaged hl hw u).2.2 x hx).2.neg).congr_deriv (by ring)
  exact continuousOn_const.mul
    (((Trajectory.center_cont h hw).comp continuous_fst).continuousOn.sub (mean_joint h hw))

end Moving

end PeriodicFronts
