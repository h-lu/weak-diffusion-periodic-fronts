module
public import Solutions.InverseFlow
public import Solutions.OuterBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cumulative mass along compact sets of entire solutions

The normalization uses the physical half-line observation. The equation
for this primitive has no unknown function of time.
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter MeasureTheory Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η t x : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)}

structure Invariant (ε η : ℝ) (K : Set (X d)) : Prop where
  visc : 0 < ε
  relax : 0 < η
  compact : IsCompact K
  through : ∀ x ∈ K, ∃ Y, CompleteIn ε η K Y ∧ Y 0 = x

theorem Plan.Dynamics.invariant {U : Evolution d} (h : Dynamics ε η U) (hε : 0 < ε)
    (hη : 0 < η) (q : D d) : Invariant ε η (omega U q) :=
  ⟨hε,hη,(h.2 q).2.1,(h.2 q).2.2.2⟩

theorem Invariant.traj (h : Invariant ε η K) {q : X d} (hq : q ∈ K) :
    ∃ Y n, CompleteIn ε η K Y ∧ FullProfile ε Y n ∧ Y 0 = q := by
  obtain ⟨Y,hy,rfl⟩ := h.through q hq
  obtain ⟨n,hn⟩ := hy.fullProfile h.visc h.relax
  exact ⟨Y,n,hy,hn,rfl⟩

def cumulative (q : X d) (x : ℝ) : ℝ :=
  observe (base q) / 4 + anchored (density (base q)) x

theorem cumulative_zero (q : X d) : cumulative q 0 = observe (base q) / 4 := by
  simp [cumulative,anchored]

theorem FullProfile.cumulative_eq (h : FullProfile ε Y n) (t x : ℝ) :
    cumulative (Y t) x = sensor Y t / 4 + anchored (n t) x :=
  congrArg (sensor Y t / 4 + ·)
    (intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (h.version t).symm))

theorem FullProfile.cumulative_space (h : FullProfile ε Y n) (t x : ℝ) :
    HasDerivAt (cumulative (Y t)) (n t x) x := by
  rw [funext (h.cumulative_eq t)]
  exact (anchored_deriv (h.space t).continuous x).const_add _

theorem FullProfile.cumulative_time (h : FullProfile ε Y n) (hc : ClassicalOn ε η univ Y)
    (hε : 0 < ε) (hη : 0 < η) (t x : ℝ) :
    HasDerivAt (fun s => cumulative (Y s) x)
      (F (electric Y t) * (n t x * (1 - n t x)) + ε * deriv (n t) x) t := by
  obtain ⟨s,hs⟩ := exists_lt t
  let u := evolveN hε hη (base (Y s))
  let Z := evolveD hε hη (base (Y s))
  have hu : HasProfile ε Z u := evolveN_hasProfile hε hη _
  let a := (t-s)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hs)
  have ht : a < t-s := half_lt_self (sub_pos.mpr hs)
  have he := ((hu.primitive_time ha ht x).add_const (observe (Z a)/4)).comp_sub_const t s
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [boundaryFlux,flux,spatialD,coeff]
    unfold Z u
    rw [hc.earlier hε hη hs,← h.classical.earlier hc hε hη hs]
    rfl
  filter_upwards [Ioi_mem_nhds (show s+a < t by linarith)] with r hr
  have hr' : a < r-s := by change s+a < r at hr; linarith
  have hs' : s < r := by linarith
  have hf := hu.observation (evolveN_regular hε hη _) ha hr'.le
  rw [h.cumulative_eq,sensor,h.classical.earlier hc hε hη hs',← hc.earlier hε hη hs']
  change observe (Z (r-s))/4 + anchored (u (r-s)) x = _
  unfold primitive
  linarith only [hf]

theorem Invariant.cumulative_dist (h : Invariant ε η K) {p q : X d} (hp : p ∈ K) (hq : q ∈ K)
    (x : ℝ) : |cumulative p x - cumulative q x| ≤ 2 * dist (base p) (base q) := by
  obtain ⟨Y,n,_,hn,rfl⟩ := h.traj hp
  obtain ⟨Z,m,_,hm,rfl⟩ := h.traj hq
  rw [hn.cumulative_eq,hm.cumulative_eq,add_sub_add_comm,sensor,sensor,← sub_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [anchored_dist (hn.space 0).continuous (hm.space 0).continuous
    (hn.version 0) (hm.version 0) x,observe_dist (base (Y 0)) (base (Z 0))]

end PeriodicFronts
