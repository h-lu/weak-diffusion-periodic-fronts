module
public import Solutions.PulseBlend
public import Solutions.Baire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# One fixed physical perturbation for any prescribed rate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

theorem hDist_triangle (x y z : X d) : hDist x z ≤ hDist x y + hDist y z := by
  unfold hDist
  rw [add_add_add_comm (dist (jet x) (jet y))]
  exact add_le_add (dist_triangle _ _ _) (abs_sub_le _ _ _)

theorem RegularPeriodic.distH_lipschitz (h : RegularPeriodic ε η Y) :
    LipschitzWith 1 (fun x => distH x Y) := by
  have he (x y : X d) : distH x Y - distH y Y ≤ dist x y := by
    obtain ⟨s,hs⟩ := h.min_hDist y
    rw [← hs,sub_le_iff_le_add]
    exact ((distH_le _ _ s).trans (hDist_triangle _ y _)).trans
      (add_le_add (hDist_le_dist _ _) le_rfl)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  refine abs_sub_le_iff.mpr ⟨he x y,?_⟩
  rw [dist_comm]
  exact he y x

namespace Pulse.Tube
variable {U : Evolution d} {M D ρ : ℝ} (h : Tube ε η U Y n M D ρ)
include h

theorem residual (σ : ℝ → ℝ) (hs : Tendsto σ atTop (𝓝 0)) :
    Dense (⋂ j : ℕ, {x : X d | ρ/2 < dist x (Y 0) ∨
      ∃ t : ℝ, (j:ℝ)+1 ≤ t ∧ ((j:ℝ)+1)*σ t < distH (U (base x) t) Y}) := by
  letI : CompleteSpace (X d) := (baire_goal d).2.1
  apply dense_iInter_of_isOpen_nat
  · intro j
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hx with hx | ⟨t,ht,he⟩
    · filter_upwards [((continuous_id.dist (continuous_const (y := Y 0))).tendsto x
        ).eventually_const_lt hx] with y hy
      exact Or.inl hy
    · have ht' := lt_of_lt_of_le (by positivity : (0:ℝ)<(j:ℝ)+1) ht
      have hc : Continuous (fun z : X d => distH (U (base z) t) Y) :=
        h.periodic.distH_lipschitz.continuous.comp
          ((h.law.1.2.2.1 t ht').comp (continuous_base d))
      filter_upwards [(hc.tendsto x).eventually_const_lt he] with y hy
      exact Or.inr ⟨t,ht,hy⟩
  · intro j
    refine Metric.dense_iff.mpr (fun x δ hδ => ?_)
    by_cases hx : ρ/2 < dist x (Y 0)
    · exact ⟨x,Metric.mem_ball_self hδ,Or.inl hx⟩
    have hx' : dist x (Y 0) < ρ :=
      lt_of_le_of_lt (le_of_not_gt hx) (half_lt_self h.size)
    obtain ⟨c,T,hc,_,he⟩ := h.subball x hx' hδ
    have hv := hs.const_mul ((j:ℝ)+1)
    rw [mul_zero] at hv
    obtain ⟨t,ha,hb,ht⟩ := ((hv.eventually_lt_const hc).and
      ((eventually_ge_atTop T).and (eventually_ge_atTop ((j:ℝ)+1)))).exists
    obtain ⟨z,hz,hz'⟩ := he t hb
    exact ⟨z,Metric.mem_ball.mpr hz,Or.inr ⟨t,ht,ha.trans_le hz'⟩⟩

theorem slow : ArbitrarilySlow U Y := by
  intro σ hσ hs δ hδ
  have ha := lt_min (half_pos h.size) hδ
  obtain ⟨x,hx,he⟩ := (h.residual σ hs).exists_mem_open Metric.isOpen_ball
    ⟨Y 0,Metric.mem_ball_self ha⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (Metric.mem_ball.mp he)
  have hu (M t₀ : ℝ) : ∃ t : ℝ, t₀ ≤ t ∧ 0 < t ∧ M*σ t < distH (U (base x) t) Y := by
    obtain ⟨j,hj⟩ := exists_nat_gt (max M t₀)
    obtain ⟨hm,ht⟩ := max_lt_iff.mp hj
    obtain ⟨t,hb,hc⟩ := (mem_iInter.mp hx j).resolve_left (not_lt.mpr h₁.le)
    have ht' := lt_of_lt_of_le (by positivity : (0:ℝ)<(j:ℝ)+1) hb
    refine ⟨t,le_trans (by linarith only [ht]) hb,ht',lt_of_le_of_lt ?_ hc⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (hσ t ht'.le).le
  refine ⟨x,dist_pos.mpr ?_,h₂,fun M _ t₀ _ => ?_⟩
  · intro hx₀
    obtain ⟨t,_,ht,hb⟩ := hu 1 0
    rw [hx₀,h.law.1.2.2.2.2 Y h.periodic.1 0 t ht.le,zero_add,one_mul] at hb
    have hle := ((distH_le (Y t) Y t).trans (hDist_le_dist _ _))
    rw [dist_self] at hle
    exact (not_lt_of_ge hle) ((hσ t ht.le).trans hb)
  · obtain ⟨t,ht,_,he'⟩ := hu M t₀
    exact ⟨t,ht,he'⟩

end Pulse.Tube
end PeriodicFronts
