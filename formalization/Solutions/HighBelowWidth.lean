module
public import Solutions.HighBelowPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Width and response scale on the lower side
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (h : Zone d f w)
include h
variable (hp : TrialFlow.project d f w < center d f w)
include hp

theorem Zone.below_width :
    1-f.z sLow ≤ 201/100*(TrialFlow.project d f w*gap d) := by
  have hf := h.valid
  have hz := hf.level low_band
  have hl := CutCost.project_below hf h.speed hp (right_mem_Icc.mpr hz.1)
  have hq := project_pos hf h.speed
  have hr := sub_pos.mpr hz.2
  have hb := LowerPrice.boundary_price hf h.speed
  have ht : press f w (f.z sLow)*(1+f.z sLow) ≤ 2*TrialFlow.project d f w := by
    linarith only [mul_le_mul_of_nonneg_right hl (add_nonneg zero_le_one hz.1),
      mul_le_mul_of_nonneg_left hz.2.le hq.le]
  have hu : 0 ≤ JointMass.amount d f :=
    add_nonneg h.near.1.le (mul_nonneg (JointMass.tariff_pos hf).le (sq_nonneg _))
  have hh := hb.trans (mul_le_mul_of_nonneg_right ht hu)
  rw [JointMass.amount,LowerPrice.length] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h.tariff
    (mul_nonneg hq.le (sq_nonneg (1-f.z sLow))),
    mul_le_mul_of_nonneg_right (h.below_clip hp) hr.le,hr]

theorem Zone.below_gain :
    UpperPrice.gain d f (TrialFlow.project d f w) ≤ 213/100*(TrialFlow.project d f w*gap d) := by
  have hq := project_pos h.valid h.speed
  have hh := (h.valid.level low_band).1
  have hr : UpperPrice.reserve d f ≤ 324/100*gap d := by
    rw [UpperPrice.reserve]
    linarith only [h.rho_sq,mul_le_mul_of_nonneg_right h.tariff (sq_nonneg (capLength d))]
  rw [UpperPrice.gain,div_le_iff₀ (by linarith only [hh])]
  linarith only [mul_le_mul_of_nonneg_right hr hq.le,h.below_width hp,
    mul_le_mul_of_nonneg_left h.crossing (mul_pos hq h.near.1).le,mul_pos hq h.near.1]

theorem Zone.below_tariff :
    LowerPrice.tariff d f (TrialFlow.project d f w) ≤ 21/10*(TrialFlow.project d f w*gap d) := by
  have hq := project_pos h.valid h.speed
  have hg := h.near.1
  have he := LowerPrice.gain_pos h.near h.valid hq
  rw [LowerPrice.tariff,LowerPrice.length]
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,(mul_le_mul (h.below_width hp) (h.below_gain hp) he.le
    (by positivity)).trans (by linarith only [sq_nonneg (TrialFlow.project d f w*gap d)])⟩

end HighZone

end PeriodicFronts
