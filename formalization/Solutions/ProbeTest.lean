module
public import Solutions.ProbeCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Regularity of the moving bounded weights on the entire line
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

variable {R S : ℝ → ℝ}

theorem skew_abs (d ν t x : ℝ) : |skew d ν t x| ≤ 1 :=
  abs_le.mpr ⟨(neg_one_lt_tanh _).le,(tanh_lt_one _).le⟩

theorem skew_reg (d ν : ℝ) : OnStrips (skew d ν) := by
  refine ⟨?_,fun _ _ _ => ⟨1,zero_le_one,fun _ _ _ => skew_abs _ _ _ _⟩⟩
  exact (stretch_smooth.continuous.comp
    (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn

theorem probe_reg (hr : Continuous R) (d ν : ℝ) : OnStrips (probe d ν R) := by
  refine ⟨?_,fun _ _ _ => ⟨1,zero_le_one,fun t _ x => ?_⟩⟩
  · have hs : Continuous (spread ν) := by unfold spread; fun_prop
    have h₁ : Continuous (fun z : ℝ × ℝ => spread ν (z.2-d)) :=
      hs.comp (continuous_snd.sub continuous_const)
    exact (h₁.div ((Real.continuous_exp.comp (hr.comp continuous_fst)).add h₁)
      (fun _ => (add_pos (exp_pos _) (spread_pos _ _)).ne')).continuousOn
  rw [probe,abs_of_pos (cut_pos _ _ _)]
  exact (cut_lt _ _ _).le

theorem gate_reg {W : ST} (hw : OnStrips W) :
    OnStrips (fun t x => gate (W t x)) := hw.mul ((OnStrips.const 1).sub hw)

theorem probe_smooth (hr : Continuous R) (d ν : ℝ) : SpatialRegular (probe d ν R) := by
  have hw := probe_reg hr d ν
  have hm := skew_reg d ν
  refine ⟨hw,?_,?_,fun t _ x => ?_,fun t _ x => ?_⟩
  · rw [show spatialD (probe d ν R) = fun t x =>
        ν * skew d ν t x * gate (probe d ν R t x) from funext fun t => funext (probe_one _ _ _ _)]
    exact ((OnStrips.const ν).mul hm).mul (gate_reg hw)
  · rw [show spatialD (spatialD (probe d ν R)) = fun t x =>
        ν^2*gate (probe d ν R t x)*(1-2*probe d ν R t x*(skew d ν t x)^2)
        from funext fun t => funext (probe_two _ _ _ _)]
    simp only [sq]
    exact ((OnStrips.const _).mul (gate_reg hw)).mul
      ((OnStrips.const _).sub (((OnStrips.const _).mul hw).mul (hm.mul hm)))
  · rw [probe_one]
    exact probe_dx _ _ _ _ _
  rw [probe_two]
  exact probe_dxx _ _ _ _ _

theorem probe_test (hr : ∀ t, HasDerivAt R (S t) t) (hs : Continuous S)
    (d ν : ℝ) : Transport.Test (probe d ν R) (probeTime d ν R S) := by
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt
  exact ⟨probe_smooth hR d ν,(OnStrips.coeff hs.neg.continuousOn).mul
    (gate_reg (probe_reg hR d ν)),fun t _ x => cut_dr (hr t) _ _,
    fun _ _ _ => (cut_pos _ _ _).le⟩

end Attract

end PeriodicFronts
