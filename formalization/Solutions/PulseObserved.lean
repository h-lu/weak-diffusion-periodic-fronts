module
public import Solutions.PulseInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Direct observation of the nonlinear solution at the requested delay
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

namespace Pulse
variable {U : Evolution d} {C H M D ρ S a r m δ u : ℝ}
  {Q : ℝ → PeriodicFronts.D d}

theorem Inward.increase (h : Inward ε Q n a S C) (hs : S ≤ r) :
    Inward ε Q n a r C := by
  refine ⟨h.profile,h.decay,h.radius.trans_le hs,h.bound,h.scale,h.speed,fun t ht => ?_⟩
  obtain ⟨v,hv,he⟩ := h.motion _ ht
  exact ⟨v,hv,fun x hx => he _ (hs.trans hx)⟩

def reach (ε M : ℝ) := ε+20*M+1

def core (ε M : ℝ) := max 2 (M/tolerance ε M)

theorem moment_dist (hu : 0 ≤ u) (hd : 0 ≤ δ)
    (hw : weighted (moment d u) p q ≤ ENNReal.ofReal δ) : dist p q ≤ δ := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((dist_le_weighted p q (moment_one_le d hu)).trans hw)
  rwa [ENNReal.toReal_ofReal dist_nonneg,ENNReal.toReal_ofReal hd] at he

namespace Tube
variable (h : Tube ε η U Y n M D ρ)
include h

theorem reach_one : 1 < reach ε M := by
  unfold reach
  linarith only [h.visc,h.bounds.pos]

theorem delayed (hs : core ε M ≤ S) (hH : 0 < H) :
    ∃ k T : ℝ, 0 < k ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ p : X d, dist p (Y 0) ≤ ρ →
      ∀ m : ℝ, 0 < m → dist p (Y 0) ≤ H*m →
      (∀ r ∈ Icc S (reach ε M*(1+t)), m ≤ missing (base p) r) →
        k*m ≤ distH (U (base p) t) Y := by
  have hM := h.bounds.pos
  obtain ⟨hl,hr⟩ := max_le_iff.mp hs
  have hS : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hl
  obtain ⟨K,T,hK,hT,hT'⟩ := delay (d := d) h.visc
    (a := 1/(2*M)) (by positivity) hS (C := 20*M) (by positivity) (mul_pos h.factor hH)
  refine ⟨1/(8*K),max 1 T,by positivity,le_max_left _ _,fun t ht p hp m hm hd hi => ?_⟩
  have ht' := (le_max_right (1:ℝ) T).trans ht
  refine h.distance_lower (hT.trans_le ht') hK
    (hT' t ht' _ _ ((h.propagate hp).increase hr) _ hm ?_ ?_)
  · intro s hb r
    refine le_trans ?_ (h.lower hp hb r)
    rw [mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hd h.factor.le)
  rw [evolveD_zero]
  exact hi

theorem upper_at (hu : 0 ≤ u) (hd : δ ∈ Ioc (0:ℝ) ρ) (ht : 0 ≤ t) :
    BddAbove (errorsAt U Y u δ t) := by
  refine ⟨D*δ,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have he := moment_dist hu hd.1.le hp
  obtain ⟨θ,hθ,_⟩ := h.control _ (he.trans hd.2) _ ht
  exact (distH_le_distZero _ _).trans ((distZero_le _ _ θ).trans
    (hθ.trans (mul_le_mul_of_nonneg_left he h.factor.le)))

theorem pulse_uniform :
    ∃ b k T : ℝ, 0 < b ∧ 0 < k ∧ 1 ≤ T ∧
      ∀ t : ℝ, T ≤ t → ∀ m ∈ Ioc (0:ℝ) b,
        ∃ p, Input Y p (reach ε M*(1+t)+2) m ∧ k*m ≤ distH (U (base p) t) Y := by
  obtain ⟨b,hb,hi⟩ := inputs h.shape
  obtain ⟨k,T,hk,hT,he⟩ := h.delayed le_rfl pulseCost_pos
  refine ⟨min b (ρ/pulseCost),k,T,lt_min hb (div_pos h.size pulseCost_pos),hk,hT,?_⟩
  intro t ht m hm
  obtain ⟨ha,hc⟩ := le_min_iff.mp hm.2
  have hw := le_mul_of_one_le_left (by linarith : 0 ≤ 1+t) h.reach_one.le
  obtain ⟨p,hp⟩ := hi (reach ε M*(1+t)+2) (by linarith) m ⟨hm.1,ha⟩
  refine ⟨p,hp,he _ ht p (hp.distance.trans ((le_div_iff₀' pulseCost_pos).mp hc))
    _ hm.1 hp.distance (fun r hr => ?_)⟩
  exact (hp.initial h.shape ((le_max_left _ _).trans hr.1)
    (by linarith only [hr.2])).ge

end Tube
end Pulse
end PeriodicFronts
