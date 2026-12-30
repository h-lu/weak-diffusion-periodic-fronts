module
public import Solutions.MixTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common even weights for the three quantities in stretched space
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

def power (α x : ℝ) := B x ^ (-α)

theorem power_pos (α : ℝ) (hx : x ∈ openLevels) : 0 < power α x :=
  Real.rpow_pos_of_pos (B_pos hx) _

theorem power_one (ha : 0 ≤ α) (hx : x ∈ openLevels) : 1 ≤ power α x :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (B_pos hx) (B_le_one x) (neg_nonpos.mpr ha)

theorem weight_upper (ha : α ∈ Ioo (0:ℝ) 1) (hx : x ∈ levels) :
    B x^α ≤ 2*(1-x)^α := by
  have hp : 0 ≤ 1+x := by linarith only [hx.1]
  rw [Green.B_split,Real.mul_rpow (sub_nonneg.mpr hx.2.le) hp,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (weight_pos α hx).le
  have hu : 1+x ≤ 2 := by linarith only [hx.2]
  exact (Real.rpow_le_rpow hp hu ha.1.le).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.2.le).trans_eq
      (Real.rpow_one _))

theorem power_estimate (ha : α ∈ Ioo (0:ℝ) 1) (hx : x ∈ openLevels)
    (h : (1-|x|)^α * |u| ≤ M) : |u| ≤ 2*M*power α x := by
  have hy : |x| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hx⟩
  have he := weight_upper ha hy
  rw [show B |x| = B x by simp [B,sq_abs]] at he
  rw [power,Real.rpow_neg (B_pos hx).le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (B_pos hx) α)]
  linarith only [h,mul_le_mul_of_nonneg_right he (abs_nonneg u)]

namespace Slice
variable (hg : Slice α g) (ha : α ∈ Ioo (0:ℝ) 1) (hx : x ∈ openLevels)
include hg ha hx

theorem density_growth : |density g x| ≤ 2*levelSize α g*power α x := by
  apply power_estimate ha hx
  have hy : |x| ∈ levels := ⟨abs_nonneg _,abs_lt.mpr hx⟩
  have he : g |x| = g x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,even_open hg.even hx]
  simpa only [density,he,B,sq_abs] using density_bound hg.finite hy

theorem primitive_growth : |anchored g x| ≤ 2*levelSize α g*power α x := by
  apply power_estimate ha hx
  have he := hg.first_bound ha.1 (show |x| ∈ levels from ⟨abs_nonneg _,abs_lt.mpr hx⟩)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at he ⊢
    exact he
  rw [abs_of_nonpos h,primitive_even hg.even hx,abs_neg] at he
  rwa [abs_of_nonpos h]

theorem potential_growth : |shapePotential g x| ≤ 8*levelSize α g*power α x := by
  have he := hg.potential_bound ha (show |x| ∈ levels from ⟨abs_nonneg _,abs_lt.mpr hx⟩)
  rw [shapePotential_even (fun _ h => even_open hg.even h) hx] at he
  rw [show 8*levelSize α g = 2*(4*levelSize α g) by ring]
  exact power_estimate ha hx he

end Slice

end Mix

end PeriodicFronts
