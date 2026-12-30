module
public import Solutions.PassDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cube root and the exact fractional error power
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i : ℝ} {f g h : ℝ → ℝ} {W V : Window} {P Q : Leg d}
variable {U T : Arc} {a e n N A₁ A₂ δ θ : ℝ}

def root (η : ℝ) := η ^ ((1:ℝ)/3)

theorem root_scale (hη : 0 < η) (hs : η ≤ 1) : Scale η (root η) := by
  refine ⟨Real.rpow_pos_of_pos hη _,Real.rpow_le_one hη.le hs (by norm_num : (0:ℝ) ≤ 1/3),?_⟩
  rw [root,← Real.rpow_mul_natCast hη.le]
  norm_num

theorem root_sq (hη : 0 < η) : root η ^ 2 = η ^ ((2:ℝ)/3) := by
  rw [root,← Real.rpow_mul_natCast hη.le]
  norm_num

theorem root_zero : Tendsto (fun p => root p.2) quadrant (𝓝 0) := by
  have hc : Continuous root := Real.continuous_rpow_const (by norm_num)
  have he : root 0 = 0 := Real.zero_rpow (by norm_num)
  simpa only [he,Function.comp_def] using (hc.tendsto 0).comp relax_zero

theorem sq_zero : Tendsto (fun p => (root p.2)^2) quadrant (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0)] using root_zero.pow 2

theorem scale_ev : ∀ᶠ p in quadrant, Scale p.2 (root p.2) := by
  filter_upwards [positive_params,relax_zero.eventually_lt_const one_pos] with p hp hs
  exact root_scale hp.2 hs.le

theorem route_ev (hm : 0 < m) :
    Small fun _ η => ∀ U, Run m η U → ∃ a b c, Route m η U a b c := by
  refine small_iff.mpr ?_
  filter_upwards [relax_zero.eventually_lt_const (by positivity : 0 < m/100000),
    relax_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/100000000)] with p hs hu U h
  exact h.route hs.le hu.le

end Passage

end PeriodicFronts
