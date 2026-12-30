module
public import Solutions.RecurPeak
public import Solutions.GaugeReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Nonconstant observed pressure at any positive entropy peak
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Recur
open SpaceJet
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

open TrialFlow

theorem inactive {b : Trial} (hf : ∀ s ∈ band, b.deviation (b.f.z s) = 0) :
    b.first + b.second + b.third + b.fourth = 0 := by
  have hr (p x : ℝ) : b.response p x = 0 := by
    have hi : (∫ s in band, deriv b.w s * ((b.q p x s - p * B x) *
        b.deviation (b.f.z s))) = ∫ _ in band, (0:ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [hf s hs,mul_zero,mul_zero]
    simp only [Trial.response,hf _ low_band,hf _ high_band,hi,integral_zero,mul_zero,
      zero_add,sub_zero,zero_div]
  simp only [Trial.first,Trial.second,Trial.third,Trial.fourth,Trial.primitive,hr,
    intervalIntegral.integral_zero,mul_zero,zero_mul,integral_zero,sub_zero,add_zero]

namespace Peak
variable (h : Peak d w G)
include h

theorem positive_response : let b := TrialFlow.trial d (G 0) w
    0 < b.first + b.second + b.third + b.fourth := by
  have hb := (realized_boundary h.near h.speed h.occurs 0).2.2.2.1
  simp only [along,rescaled_zero] at hb
  let b := TrialFlow.trial d (G 0) w
  have hg := mul_le_mul_of_nonneg_right (Dissipation.outside_gap hb) (sq_nonneg b.No)
  change 0 < b.first + b.second + b.third + b.fourth
  have hc : 0 < b.Ni^2 + b.No^2 := h.cost
  have he : b.Ni^2 + (1-b.Eo)*b.No^2 ≤
      2*(b.first + b.second + b.third + b.fourth) := h.threshold
  linarith only [he,hg,hc,sq_nonneg b.Ni]

theorem observed_change : ∃ s ∈ band,
    (G 0).mean w ((G 0).z s) ≠ (G 0).mean w ((G 0).z sLow) := by
  by_contra! he
  apply h.positive_response.ne'
  refine inactive (fun s hs => ?_)
  change width * (G 0).mean w ((G 0).z s) - width * (G 0).mean w ((G 0).z sLow) = 0
  rw [he s hs,sub_self]

theorem clock_motion : ∃ s ∈ band,
    deriv (fun t => (G t).r s - (G t).r sLow) 0 ≠ 0 := by
  obtain ⟨s,hs,he⟩ := h.observed_change
  refine ⟨s,hs,?_⟩
  rw [(Moving.spread_time h.occurs h.near.low h.speed hs 0).deriv]
  exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr he.symm)

end Peak

end Recur

end PeriodicFronts
