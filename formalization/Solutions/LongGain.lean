module
public import Solutions.LongReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Controlling the cost of the exterior derivative at the projection
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Region d f w)
include h


theorem Region.gain (he : 1-f.z sLow ≤ k*TrialFlow.project d f w*gap d)
    (hc : 0 ≤ c) (hk : 33/10+k/2 ≤ 199/100*c) :
    UpperPrice.gain d f (TrialFlow.project d f w) ≤ c*TrialFlow.project d f w*gap d := by
  have hp := project_pos h.valid h.speed
  have hz := h.crossing
  have hv : 199/100 ≤ 1+f.z sLow := by linarith only [hz]
  have ht := mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg hc hp.le) h.near.1.le)
  have hu := mul_le_mul_of_nonneg_right hk (mul_nonneg hp.le h.near.1.le)
  rw [UpperPrice.gain,div_le_iff₀ (by linarith only [hz])]
  linarith only [ht,hu,he,mul_le_mul_of_nonneg_right h.reserve hp.le]

theorem Region.lower_tariff (hp : TrialFlow.project d f w < center d f w) :
    LowerPrice.tariff d f (TrialFlow.project d f w) ≤ 34*TrialFlow.project d f w*gap d := by
  have hw := h.lower_width hp
  have hu := h.gain hw (by norm_num : (0:ℝ) ≤ 18) (by norm_num)
  have hv := project_pos h.valid h.speed
  have hg := h.near.1
  have he := LowerPrice.gain_pos h.near h.valid hv
  rw [LowerPrice.tariff,LowerPrice.length]
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,(mul_le_mul hw hu he.le (by positivity)).trans
    (by linarith only [sq_nonneg (TrialFlow.project d f w*gap d)])⟩

theorem Region.lower_room (hp : TrialFlow.project d f w < center d f w) :
    LowerPrice.allowance d f w (TrialFlow.project d f w) ≤ 2*LowerPrice.length f := by
  have hh := LowerPrice.required_le h.near h.valid h.speed hp (TrialFlow.project d f w)
  rw [LowerPrice.required,sub_self,mul_zero,add_zero] at hh
  exact sub_le_self _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mul_nonneg
    (add_nonneg zero_le_one (h.valid.level low_band).1)
    ((JointMass.cost_nonneg h.near h.valid h.speed).trans hh)))

end LongRange

end PeriodicFronts
