module
public import Solutions.MixSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Centered first moment and the potential at the degenerate end
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem primitive_balance (hg : ContinuousOn g openLevels) (hy : y ∈ levels) :
    (∫ x in Ico 0 y, (1-x)*g x) = (1-y)*anchored g y + anchored (anchored g) y := by
  let H := fun x => (1-x)*anchored g x + anchored (anchored g) x
  have hd (x : ℝ) (hx : x ∈ openLevels) : HasDerivAt H ((1-x)*g x) x :=
    ((((hasDerivAt_id' x).const_sub 1).fun_mul (level_primitive_deriv hg hx)).fun_add
      (level_primitive_deriv (primitive_cont hg) hx)).congr_deriv (by ring)
  have hi := level_integral (g := fun x => (1-x)*g x)
    ((continuousOn_const.sub continuousOn_id).mul hg) (levels_open hy)
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ hx => hd _ (level_segment (levels_open hy) hx)) hi]
  rw [show H 0 = 0 by simp [H,anchored],sub_zero]

theorem primitive_even (he : ∀ y ∈ levels, g (-y) = g y) (hx : x ∈ openLevels) :
    anchored g (-x) = -anchored g x := by
  rw [anchored_scaled,anchored_scaled g x,neg_mul]
  refine congrArg Neg.neg (congrArg (x * ·) (intervalIntegral.integral_congr ?_))
  intro u hu
  dsimp only
  rw [neg_mul,even_open he (level_scale hx hu)]

namespace Slice
variable (hg : Slice α g)
include hg

theorem representation (hy : y ∈ levels) :
    B y * shapePotential g y = 2*((1-y)*anchored g y + Green.after g y) := by
  have hi := hg.centered.1
  have h₁ := hi.mono_set (Ico_subset_Ico_right hy.2.le)
  have h₂ := hi.mono_set (Ico_subset_Ico_left hy.1)
  have hh := hg.centered.2
  rw [levels,← Ico_union_Ico_eq_Ico hy.1 hy.2.le,setIntegral_union
    Ico_disjoint_Ico_same measurableSet_Ico h₁ h₂,primitive_balance hg.cont hy] at hh
  have hb := B_pos (levels_open hy)
  rw [shapePotential,Green.after]
  field_simp
  linarith only [hh]

theorem first_bound (ha : 0 < α) (hy : y ∈ levels) :
    (1-y)^α * |anchored g y| ≤ levelSize α g := by
  have hi : Ico 0 y ⊆ levels := Ico_subset_Ico_right hy.2.le
  have hj := ((hg.cont.mono (show Icc 0 y ⊆ openLevels from fun _ hx =>
    levels_open (level_between zero_level hy hx))).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ico_subset_Icc_self
  have hu : |∫ x in Ico 0 y, g x| ≤ ∫ x in Ico 0 y, |g x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      (μ := volume.restrict (Ico 0 y))
  rw [anchored,intervalIntegral.integral_of_le hy.1,← integral_Ico_eq_integral_Ioc]
  apply le_trans (mul_le_mul_of_nonneg_left hu (weight_pos α hy).le)
  rw [← integral_const_mul]
  exact (setIntegral_mono_on (hj.norm.const_mul _) (hg.finite.1.mono_set hi)
    measurableSet_Ico fun x hx => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (sub_le_sub_left hx.2.le 1) ha.le)
      (abs_nonneg (g x))).trans (partial_mass hg.finite hi)

end Slice

end Mix

end PeriodicFronts
