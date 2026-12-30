module
public import Solutions.MomentSharp
public import Solutions.Mixtures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Delayed deviations in every open ball of the physical slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {U : Evolution d} {M D ρ a δ : ℝ}

/-- The electric variable can stay fixed at the centre of the ball. The mixing
parameter scales the density perturbation in both norms at the same time. -/
theorem blend (x y : X d) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ z : X d, dist z x ≤ a*dist y x ∧ ∀ r : ℝ,
      missing (base z) r = (1-a)*missing (base x) r + a*missing (base y) r := by
  obtain ⟨z,he,hf,hj⟩ := regular_mixture x y ha
  have hu : deltaN z x =ᵐ[volume] fun w => a*deltaN y x w := by
    filter_upwards [hf] with w hw
    simp only [deltaN,hw]
    ring
  refine ⟨z,?_,fun r => ?_⟩
  · have hv : (fun w => |deltaN z x w|) =ᵐ[volume] fun w => a*|deltaN y x w| := by
      filter_upwards [hu] with w hw
      rw [hw,abs_mul,abs_of_nonneg ha.1]
    rw [dist_as_sum,dist_as_sum,mixture_hDist ha.1 he hj,
      integral_congr_ae hv,integral_const_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg _)) ha.1) le_rfl
  · have hi : (∫ w in (d-r)..(d+r), deltaN z x w) =
        a*(∫ w in (d-r)..(d+r), deltaN y x w) := by
      rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hu),
        intervalIntegral.integral_const_mul]
    have hv : missing (base x) r - missing (base z) r =
        a*(missing (base x) r - missing (base y) r) := by
      rw [missing_sub,missing_sub]
      exact hi
    linarith only [hv]

/-- At a sufficiently large distance from the centre, the initial deficit of
the centre of any prescribed ball is arbitrarily small. Mixing in a delayed
deficit is then effective regardless of its sign. -/
theorem Tube.subball (h : Tube ε η U Y n M D ρ) (x : X d)
    (hx : dist x (Y 0) < ρ) (hδ : 0 < δ) :
    ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ∃ z : X d, dist z x < δ ∧ c ≤ distH (U (base z) t) Y := by
  obtain ⟨b,hb,hb'⟩ := inputs h.shape
  have hp := h.size
  have hc := pulseCost_pos
  have hD : 0 < pulseCost*b+ρ := by positivity
  have hA := div_pos (lt_min hδ (sub_pos.mpr hx)) hD
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min one_pos hA)
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  have ha₃ := (lt_div_iff₀ hD).mp ha₂
  let m := a*b/2
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨S,hS⟩ := eventually_atTop.1
    (((tendsto_zero h.shape x).eventually_const_lt (neg_lt_zero.mpr hm)).and
      (eventually_ge_atTop (core ε M)))
  have hs := (hS S le_rfl).2
  obtain ⟨k,T,hk,hT,he⟩ := h.delayed hs (div_pos hp hm)
  refine ⟨k*m,T,mul_pos hk hm,hT,fun t ht => ?_⟩
  have ht₁ := hT.trans ht
  have hl : 4 ≤ reach ε M*(1+t)+2 := by
    nlinarith only [h.reach_one,ht₁]
  obtain ⟨y,hy⟩ := hb' _ hl b ⟨hb,le_rfl⟩
  obtain ⟨z,hz,hz'⟩ := blend x y ⟨ha.le,ha₁.le⟩
  have hxy := (dist_triangle y (Y 0) x).trans
    (add_le_add hy.distance ((dist_comm _ _).le.trans hx.le))
  have hz₁ := lt_min_iff.mp ((hz.trans (mul_le_mul_of_nonneg_left hxy ha.le)).trans_lt ha₃)
  have hz₂ : dist z (Y 0) ≤ ρ :=
    (dist_triangle z x (Y 0)).trans (lt_sub_iff_add_lt.mp hz₁.2).le
  refine ⟨z,hz₁.1,he t ht z hz₂ m hm (by rwa [div_mul_cancel₀ _ hm.ne']) ?_⟩
  intro r hr
  have hi := (hS r hr.1).1.le
  have hr₁ : 2 ≤ r := (le_max_left _ _).trans (hs.trans hr.1)
  rw [hz',hy.initial h.shape hr₁ (by linarith only [hr.2])]
  have hv := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha₁.le)
  have hm₁ : 2*m = a*b := by unfold m; ring
  linarith only [hv,hm₁,mul_pos ha hm]

end Pulse
end PeriodicFronts
