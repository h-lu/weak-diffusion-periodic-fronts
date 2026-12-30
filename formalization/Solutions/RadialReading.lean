module
public import Solutions.SquareLower
public import Solutions.AlternatingLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Joint continuity of the observed shift, crossing and clock on a realized limit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

variable {W : Window} {A : Sample d} {G : ℝ → Shape} {H : ℕ → ST} {U : ST} {τ δ : ℝ}

theorem repeat_limit (h : SmoothLimit openLevels H U) :
    SmoothLimit openLevels (fun _ => U) U := by
  refine ⟨fun _ => h.smooth,h.smooth,fun n p hp => ?_⟩
  exact (((h.jets n).continuousOn.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).tendsto.comp tendsto_snd)

namespace Trajectory
variable (h : SampleLimit A W k M G)
include h

theorem observation :
    ContinuousOn (fun p : ℝ × ℝ => ((G p.1).r p.2,(G p.1).z p.2)) (plane band) := by
  rintro ⟨t,s⟩ ⟨_,hs⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  obtain ⟨ht,hm⟩ := tendsto_nhdsWithin_iff.mp hv
  exact (repeat_limit h.smooth).reading_limit tendsto_id
    ((continuous_fst.tendsto _).comp ht) ((continuous_snd.tendsto _).comp ht)
    (r := fun i => (G (v i).1).r (v i).2) (z := fun i => (G (v i).1).z (v i).2)
    (hm.mono fun i hi => (h.readout _).read _ hi.2)
    (h.readout t).regular ((h.readout t).read _ hs)

theorem density (hw : Speed w) :
    ContinuousOn (fun p : ℝ × ℝ => w p.2 * (G p.1).j p.2) (plane band) :=
  by
  have hc : ContinuousOn (fun p : ℝ × ℝ => w p.2) (plane band) :=
    hw.2.1.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact hc.mul
    (continuousOn_const.div (B_cont.comp_continuousOn (observation h).snd) fun p hp =>
      (B_pos (levels_open ((h.readout p.1).valid.level hp.2))).ne')

theorem slope_joint :
    ContinuousOn (fun p : ℝ × ℝ => (G p.1).u p.2) (plane openLevels) :=
  h.smooth.values.continuousOn

theorem derivative_joint :
    ContinuousOn (fun p : ℝ × ℝ => deriv (G p.1).u p.2) (plane openLevels) := by
  refine (h.smooth.jets 1).continuousOn.congr (fun p _ => ?_)
  exact (congrFun (SpaceJet.dx_one (fun t => (G t).u) p.1) p.2).symm

end Trajectory

end Radial

end PeriodicFronts
