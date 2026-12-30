module
public import Solutions.CappedTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A weighted bound in the original extended reals and both phase limits
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

theorem small_input (hν : 0 ≤ ν) (hρ : 0 ≤ ρ)
    (he : weighted (exponential d ν) p q ≤ ENNReal.ofReal ρ) :
    weighted (exponential d ν) p q < ⊤ ∧ dist p q ≤ ρ := by
  have hw := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hw,(le_value hν hw).trans ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hρ)

theorem decay_limit (hg : 0 < γ) (C x : ℝ) :
    Tendsto (fun t => C*exp (-(γ*t))*x) atTop (𝓝 0) := by
  have hh := ((tendsto_exp_atBot.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg
      (neg_neg_of_pos hg))).const_mul C).mul_const x
  simpa only [Function.comp_def,id_eq,neg_mul,mul_zero,zero_mul] using hh

theorem decay_consequences (hν : 0 ≤ ν) (hc : 0 < C) (hg : 0 < γ)
    (hw : weighted (exponential d ν) (Y 0) q < ⊤)
    (he : ∀ t : ℝ, 0 ≤ t → weighted (exponential d ν) (Y t) (Φ (t+u)) ≤
      ENNReal.ofReal (C * exp (-(γ*t)) * weightSize ν (Y 0) q)) :
    PhaseLimit Y Φ u ∧
    Tendsto (fun t => weighted (exponential d ν) (Y t) (Φ (t+u))) atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 ≤ t → weighted (exponential d ν) (Y t) (Φ (t+u)) ≤
      ENNReal.ofReal (C * exp (-γ*t)) * weighted (exponential d ν) (Y 0) q := by
  have hh := decay_limit hg C (weightSize ν (Y 0) q)
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh,?_,fun t ht => ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (small_input hν (mul_nonneg (mul_pos hc (exp_pos _)).le
      (weightSize_nonneg _ _ _)) (he t ht)).2
  · have hl := ENNReal.tendsto_ofReal hh
    rw [ENNReal.ofReal_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => bot_le) ((eventually_ge_atTop (0:ℝ)).mono he)
  · have hi := he t ht
    rwa [neg_mul,← ENNReal.ofReal_toReal hw.ne,← ENNReal.ofReal_mul
      (mul_pos hc (exp_pos _)).le]

end Attract

end PeriodicFronts
