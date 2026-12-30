module
public import Solutions.PolynomialLift
public import Solutions.FrontTrace
public import Solutions.PointTrace
public import Solutions.ContinuousFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Trace of the true evolution in the joint space, uniformly for nearby compatible data
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

variable {d ε η t δ : ℝ} {q : D d} {w z : LiftSpace}
variable (hε : 0 < ε) (hη : 0 < η)

/-- The zero-time value uses the representative supplied by the datum. -/
def joint (q : D d) (w : LiftSpace) (t : ℝ) : LiftSpace :=
  if 0 < t then lifted hε hη q t else w

theorem joint_zero (q : D d) (w : LiftSpace) : joint hε hη q w 0 = w := by simp [joint]

theorem joint_pos (q : D d) (w : LiftSpace) (ht : 0 < t) :
    joint hε hη q w t = lifted hε hη q t := if_pos ht

theorem joint_fits (hw : Fits q w) {s : ℝ} (hs : 0 ≤ s) :
    Fits (evolveD hε hη q s) (joint hε hη q w s) := by
  rcases hs.eq_or_lt with hs|hs
  · rwa [← hs,joint_zero,evolveD_zero]
  rw [joint_pos hε hη _ _ hs]
  exact lifted_fits hε hη _ hs

def rawLift (z : LiftSpace) (x : ℝ) := z.2 x + ref x

theorem rawLift_bdd (z : LiftSpace) (x : ℝ) : |rawLift z x| ≤ ‖z.2‖ + 1 :=
  (abs_add_le _ _).trans (add_le_add (tail_point _ _) (ref_abs _))

theorem rawLift_uniform (z : LiftSpace) : UniformContinuous (rawLift z) := by
  have hr : LipschitzWith 1 ref := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact (slope_bound hasDeriv_ref refD_abs y x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  exact (ZeroAtInftyContinuousMap.uniformContinuous z.2).add hr.uniformContinuous

theorem Fits.raw_version (hw : Fits q w) : raw q.val =ᵐ[volume] rawLift w := by
  filter_upwards [hw.2] with x hx
  rw [rawLift,hx,sub_add_cancel]
  rfl

include hε in
theorem initial_gap (hw : Fits q w) (z : LiftSpace) (ht : 0 < t) (x : ℝ) :
    |sweep (kernel ε t) (raw q.val) x - sweep (kernel ε t) (rawLift z) x| ≤ dist w.2 z.2 := by
  have hi := heat_int hε ht
  have hj (v : LiftSpace) := sweep_bdd_int hi (rawLift_uniform v).continuous (rawLift_bdd v) x
  have hgap (y : ℝ) : |rawLift w y - rawLift z y| ≤ dist w.2 z.2 := by
    rw [dist_eq_norm,rawLift,rawLift,add_sub_add_right_eq_sub]
    exact tail_point (w.2-z.2) y
  have h := sweep_bdd hi ((rawLift_uniform w).continuous.sub (rawLift_uniform z).continuous) hgap x
  rw [heat_norm hε ht,one_mul] at h
  rw [sweep_congr (EventuallyEq.refl _ _) hw.raw_version]
  simpa only [sweep,Pi.sub_apply,mul_sub,integral_sub (hj w) (hj z)] using h

theorem ambient_near (z : LiftSpace) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), 0 < p.2 →
      dist (ambientFlow hε hη p.1.1 p.2) z.1 < δ := by
  obtain ⟨C,_,hc⟩ := segment_uniform_lip hε hη zero_le_one
    (show 0 ≤ ‖z.1‖+1 by positivity)
  have hh := (ambientFlow_cont hε hη z.1) 0 (mem_Ici.mpr le_rfl)
  have h₀ : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → dist (ambientFlow hε hη z.1 t) z.1 < δ/2 := by
    have ha := hh.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    rw [ambientFlow_zero] at ha
    exact eventually_nhdsWithin_iff.mp ha
  have h₁ : Continuous (fun p : LiftSpace × ℝ => C * dist p.1.1 z.1) := by fun_prop
  have h₂ := (h₁.tendsto (z,0)).eventually_lt_const
    (show C * dist z.1 z.1 < δ/2 by simpa using half_pos hδ)
  have h₃ : Continuous (fun p : LiftSpace × ℝ => ‖p.1.1‖) := by fun_prop
  have ht := continuous_snd.tendsto (z,(0:ℝ))
  filter_upwards [ht.eventually h₀,ht.eventually (gt_mem_nhds zero_lt_one),h₂,
    (h₃.tendsto (z,0)).eventually_lt_const (lt_add_one ‖z.1‖)] with p hp hp' hg hn
  intro ht'
  have hb := hc p.1.1 z.1 _ _ (ambientFlow_segment hε hη _ zero_le_one)
    (ambientFlow_segment hε hη _ zero_le_one) hn.le (lt_add_one _).le p.2 ⟨ht'.le,hp'.le⟩
  exact (dist_triangle _ (ambientFlow hε hη z.1 p.2) _).trans_lt
    ((add_lt_add (hb.trans_lt hg) (hp ht'.le)).trans_eq (add_halves δ))

theorem tail_near (z : LiftSpace) (d : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (z,(0:ℝ)), 0 < p.2 → ∀ q : D d, Fits q p.1 →
      dist (lifted hε hη q p.2).2 z.2 < δ := by
  obtain ⟨M,_,hm⟩ := segment_bound hε hη zero_le_one
    (show 0 ≤ ‖z.1‖+1 by positivity)
  have hr : 0 < δ/4 := by positivity
  have hh := eventually_nhdsWithin_iff.mp
    (heat_trace_uc hε (rawLift_uniform z) (rawLift_bdd z) _ hr)
  have hc : Continuous (fun t => (heatCost ε * (2 * √t)) * (7*M/4)) := by fun_prop
  have h₁ := (hc.tendsto 0).eventually_lt_const (show
    (heatCost ε * (2 * √(0:ℝ))) * (7*M/4) < δ/4 by simpa using hr)
  have hn : Continuous (fun p : LiftSpace × ℝ => ‖p.1.1‖) := by fun_prop
  have hd : Continuous (fun p : LiftSpace × ℝ => dist p.1.2 z.2) := by fun_prop
  have ht := continuous_snd.tendsto (z,(0:ℝ))
  filter_upwards [ht.eventually hh,ht.eventually h₁,ht.eventually (gt_mem_nhds zero_lt_one),
    (hn.tendsto (z,0)).eventually_lt_const (lt_add_one ‖z.1‖),
    (hd.tendsto (z,0)).eventually_lt_const (show dist z.2 z.2 < δ/4 by simpa using hr)]
    with p hp hc' ht' hn' hd'
  intro hs q hq
  have hb (r : ℝ) (hr : r ∈ Icc 0 p.2) :
      |(ambientFlow hε hη q.val r).snd| ≤ M := by
    rw [← hq.1]
    exact (ambient_snd_le _).trans (hm _ hn'.le _ ⟨hr.1,hr.2.trans ht'.le⟩ _
      (ambientFlow_segment hε hη _ hr.1)).le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := 3*(δ/4)) (tail_bound fun x => ?_) (by linarith)
  have h₀ := (initial_gap hε hq z hs x).trans hd'.le
  have h₂ := hp hs x
  have h₃ := (drift_bound hε hs.le (ambientFlow_segment hε hη q.val hs.le).1 hb x).trans hc'.le
  change |(lifted hε hη q p.2).2 x - z.2 x| ≤ _
  rw [lifted_rep hε hη q hs,evolveN,profile]
  unfold rawLift at h₀ h₂
  rw [abs_le] at h₀ h₂ h₃ ⊢
  constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2,h₃.1,h₃.2]

end FieldCone
end PeriodicFronts
