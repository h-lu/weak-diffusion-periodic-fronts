module
public import Solutions.RadialOscillation
public import Solutions.NearComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The frozen far comparison goal for all realized limits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

variable {d : ℝ} {w : ℝ → ℝ} {f : Shape} {G : ℝ → Shape}

/-- The shape in a stationary anchor is only specified on the positive levels.
A sample representing it supplies a regular even extension at the centre. -/
theorem regular_anchor (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f) :
    ∃ k M f', Readout d k M f' ∧ Anchor d w f' ∧ SameShape f' f := by
  obtain ⟨A,W,k,M,H,h,he⟩ := hf.1.extract hs
  have ht : Tracks A (fun _ => H 0) :=
    h.tracks.congr (fun t => ((he t).trans (he 0).symm).1)
  have ho : Occurs d (fun _ => H 0) := ⟨fun _ => h.valid 0,W,A,h.legal,ht⟩
  exact ⟨k,M,H 0,h.readout 0,ho.anchor hs hw,he 0⟩

theorem far_entire (hs : floorS d < sLow) (hq : 5/3 ≤ gap d)
    (hw : Speed w) (hf : Anchor d w f) (ho : Occurs d G) (t : ℝ) :
    SameShape (G t) f := by
  obtain ⟨_,_,f',hr,ha,hf'⟩ := regular_anchor hs hw hf
  obtain ⟨_,_,_,_,H,h,he⟩ := ho.extract hs
  obtain ⟨k,M,h₁,h₂⟩ := Radial.shared hr h.readout
  have hb : Radial.Reference d k M w f' := ⟨⟨hs,hq,hw,ha⟩,h₁⟩
  exact ((he t).symm.trans (hb.constant h h₂ t)).trans hf'

theorem far_comparison_goal : FarComparisonGoal := by
  intro d hs hq w hw f hf
  exact (rigid_limit_iff_entire hs hw hf).mpr (fun _ ho t => far_entire hs hq hw hf ho t)

theorem nonnegative_gap (hd : 0 ≤ d) : floorS d < sLow ∧ 5/3 ≤ gap d := by
  rw [gap,floorS,max_eq_right (neg_nonpos.mpr hd),mul_zero,sub_zero]
  exact ⟨by linarith only [low_above_two],(le_div_iff₀ Cubic.width_pos).mpr
    (by unfold Cubic.width; linarith only [Stationary.band_sizes.1])⟩

theorem nonnegative_rigid (hd : 0 ≤ d) (hw : Speed w) (hf : Anchor d w f) :
    RigidLimit d w f :=
  far_comparison_goal d (nonnegative_gap hd).1 (nonnegative_gap hd).2 w hw f hf

theorem nonnegative_tracks (hd : 0 ≤ d) (hw : Speed w) (hf : Anchor d w f)
    {A : Sample d} {W : Window} (hA : A.Legal W) :
    Tracks A (fun _ => f) :=
  (nonnegative_rigid hd hw hf).tracks (nonnegative_gap hd).1 hA

theorem rigid_of_dissipation (he : EntropyGoal) (hm : MassFormGoal)
    (hs : floorS d < sLow) (hw : Speed w) (hf : Anchor d w f) : RigidLimit d w f :=
  rigid_limit_of_regions (near_rigidity_of_mass he hm) far_comparison_goal hs hw hf

end PeriodicFronts
