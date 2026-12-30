module
public import Solutions.MixPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sharp weight transfer on the remaining exterior integral
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem weight_exchange (ha : α < 1) (hy : y ∈ levels) (hx : x ∈ Ico y 1) :
    (1-y)^α * (1-x) ≤ (1-y) * (1-x)^α := by
  have hx' := sub_pos.mpr hx.2
  have hy' := sub_pos.mpr hy.2
  have he := Real.rpow_le_rpow hx'.le (sub_le_sub_left hx.1 1) (sub_nonneg.mpr ha.le)
  have hid (v : ℝ) (hv : 0 < v) : v^(1-α)*v^α = v := by
    rw [← Real.rpow_add hv,sub_add_cancel,Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_right he
    (mul_pos (Real.rpow_pos_of_pos hx' α) (Real.rpow_pos_of_pos hy' α)).le
  calc
    (1-y)^α * (1-x) = (1-y)^α * ((1-x)^(1-α)*(1-x)^α) := by rw [hid _ hx']
    _ = (1-x)^(1-α) * ((1-x)^α * (1-y)^α) := by ring
    _ ≤ (1-y)^(1-α) * ((1-x)^α * (1-y)^α) := hh
    _ = ((1-y)^(1-α)*(1-y)^α) * (1-x)^α := by ring
    _ = _ := by rw [hid _ hy']

namespace Slice
variable (hg : Slice α g)
include hg

theorem after_bound (ha : α < 1) (hy : y ∈ levels) :
    (1-y)^α * |Green.after g y| ≤ (1-y)*levelSize α g := by
  have hi : Ico y 1 ⊆ levels := Ico_subset_Ico_left hy.1
  have hu : |Green.after g y| ≤ ∫ x in Ico y 1, |(1-x)*g x| := by
    simpa only [Green.after,Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x => (1-x)*g x) (μ := volume.restrict (Ico y 1))
  apply le_trans (mul_le_mul_of_nonneg_left hu (weight_pos α hy).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (partial_mass hg.finite hi) (sub_nonneg.mpr hy.2.le))
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_mono_on ((hg.centered.1.mono_set hi).norm.const_mul _)
    ((hg.finite.1.mono_set hi).const_mul _) measurableSet_Ico ?_
  intro x hx
  simp only [abs_mul,abs_of_pos (sub_pos.mpr hx.2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_exchange ha hy hx) (abs_nonneg _)

theorem potential_bound (ha : α ∈ Ioo (0:ℝ) 1) (hy : y ∈ levels) :
    (1-y)^α * |shapePotential g y| ≤ 4 * levelSize α g := by
  have hh := hg.representation hy
  have hb := B_pos (levels_open hy)
  have hn := sub_nonneg.mpr hy.2.le
  have he := congrArg abs hh
  rw [abs_mul,abs_of_pos hb,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hu := mul_le_mul_of_nonneg_left
    (abs_add_le ((1-y)*anchored g y) (Green.after g y)) (weight_pos α hy).le
  rw [abs_mul,abs_of_nonneg hn] at hu
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left (hg.first_bound ha.1 hy) hn,
    hg.after_bound ha.2 hy,hu,congrArg ((1-y)^α * ·) he,
    mul_le_mul_of_nonneg_right (Green.B_lower hy) (size_nonneg hg.finite)]

end Slice

end Mix

end PeriodicFronts
