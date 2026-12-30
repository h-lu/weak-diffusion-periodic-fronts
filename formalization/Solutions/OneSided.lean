module
public import Solutions.OmegaLevels
public import Solutions.Steady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-sided alternatives at and above the lower fold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Set Filter Real Plan
open scoped Topology
set_option autoImplicit false
variable {d ε η a t x : ℝ} {U : Evolution d} {q : D d} {K : Set (X d)} {Y : ℝ → X d}

theorem R_middle : StrictMonoOn R (Icc eL eR) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_R.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(R_deriv _).deriv]
  have he : (1 / √10)^2 = 1 / 10 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  change -(3/50)-1/√10 < x ∧ x < -(3/50)+1/√10 at hx
  linarith only [he,mul_pos (show 0 < 1/√10-(x+3/50) by linarith)
    (show 0 < 1/√10+(x+3/50) by linarith)]

theorem Plan.CompleteIn.floor_lt (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η)
    (t : ℝ) : floorS d < sensor Y t := by
  obtain ⟨n,hn⟩ := h.fullProfile hε hη
  exact observation_strict (hn.version t) (hn.interior t)

theorem Plan.CompleteIn.sensor_pos (h : CompleteIn ε η K Y) (hε : 0 < ε) (hη : 0 < η)
    (ht : 0 ≤ electric Y t) : 0 < deriv (sensor Y) t := by
  obtain ⟨n,hn⟩ := h.fullProfile hε hη
  rw [(hn.sensor_deriv h.1 hε hη t).deriv]
  have h₁ := (hn.interior t 0).1
  have h₂ := sub_pos.mpr (hn.interior t 0).2
  have h₃ := hn.pos t 0
  unfold F
  positivity

theorem Invariant.floor_lt (h : Invariant ε η K) {p : X d} (hp : p ∈ K) :
    floorS d < stateSensor p := by
  obtain ⟨Y,hy,rfl⟩ := h.through _ hp
  exact hy.floor_lt h.visc h.relax 0

theorem Invariant.negative (h : Invariant ε η K) (hne : K.Nonempty) :
    ∃ p ∈ K, stateField p < 0 := by
  obtain ⟨p,hp,hm⟩ := h.compact.exists_isMaxOn hne (stateSensor_cont _).continuousOn
  obtain ⟨Y,hy,rfl⟩ := h.through _ hp
  refine ⟨_,hp,lt_of_not_ge fun he => ?_⟩
  have hmax : IsLocalMax (sensor Y) 0 := Eventually.of_forall fun t => hm (hy.2 t).1
  exact (hy.sensor_pos h.visc h.relax he).ne' hmax.deriv_eq_zero

namespace Plan.Dynamics

theorem one_side (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hS : sLow ≤ floorS d) (q : D d) :
    (∀ p ∈ omega U q, stateField p < eL) ∨ (∀ p ∈ omega U q, eL < stateField p) := by
  by_contra! he
  obtain ⟨⟨p,hp,hp'⟩,r,hr,hr'⟩ := he
  obtain ⟨z,hz,hz'⟩ := (h.2 q).2.2.1.2.intermediate_value hr hp
    (stateField_cont d).continuousOn ⟨hr',hp'⟩
  obtain ⟨w,hw,_,hew⟩ := h.field_level hε hη hz
  rw [hz'] at hew
  exact ((h.invariant hε hη q).floor_lt hw).not_ge (hew.trans hS)

theorem left_or_middle (h : Dynamics ε η U) (hε : 0 < ε) (hη : 0 < η)
    (hS : sLow ≤ floorS d) (hsmall : 5*(4*ε/7) < (-eL)^3) (q : D d) :
    Settled ε η U q ∨ (floorS d < sZero ∧ ∀ p ∈ omega U q, eL < stateField p) := by
  have hi := h.invariant hε hη q
  have hne := (h.2 q).2.2.1.1
  rcases h.one_side hε hη hS q with hl|hr
  · left
    exact hi.compressed hne hS (neg_pos.mpr outer_signs.1) hsmall
      (by simpa using (show ∀ p ∈ omega U q, stateField p ≤ eL from fun _ hp => (hl _ hp).le))
      (.inl (fun _ hp => (hl _ hp).le))
  right
  refine ⟨?_,hr⟩
  obtain ⟨x,hx,hx'⟩ := hi.negative hne
  obtain ⟨m,hm,_,_,hmin,_,he,_⟩ := hi.field_range hne
  have hm' : stateField m < 0 := lt_of_le_of_lt (hmin hx) hx'
  have hl := hr m hm
  have hR : R (stateField m) < sZero := R_middle
    ⟨hl.le,(hm'.trans outer_signs.2).le⟩ ⟨outer_signs.1.le,outer_signs.2.le⟩ hm'
  rw [he] at hR
  exact (hi.floor_lt hm).trans hR

end Plan.Dynamics
end PeriodicFronts
