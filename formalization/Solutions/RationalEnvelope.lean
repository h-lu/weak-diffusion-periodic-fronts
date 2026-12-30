module
public import Solutions.RationalPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Coupled polynomial inequalities for both observation charges
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def lateBound (x : ℝ) := (11/250)/high x

theorem late_pos (hx : 0 ≤ x) : 0 < lateBound x :=
  div_pos (by norm_num) (high_pos hx)

theorem early_share (hx : 0 ≤ x) : 2*(1/5)^2/low x ≤ major x := by
  rw [major,div_le_div_iff₀ (low_pos hx) (zero_lt_one.trans_le (growth_one hx))]
  unfold low growth poly
  linarith only [hx,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,sq_nonneg (x-3)]

theorem late_share (hx : 0 ≤ x) :
    (1-major x)*lateBound x ≤ 1/20*major x := by
  have h := high_pos hx
  have h' := zero_lt_one.trans_le (growth_one hx)
  unfold lateBound major
  field_simp
  unfold high growth poly
  linarith only [hx,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,sq_nonneg (x-3/2)]

theorem gap_share (hx : 0 ≤ x) :
    major x ≤ 21/40 * factor x x := by
  have hp := zero_lt_one.trans_le (growth_one hx)
  have hh := blend_pos hx
  unfold major factor
  field_simp
  unfold growth blend
  linarith only [hx,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5]

theorem energy_polynomial (hx : 0 ≤ x) :
    ((21/20*(21/40))^2*low x + (1/5*(growth x-21/40))^2) * blend x^4 ≤
      (14/25*(1+3/10*x)*growth x)^2*low x := by
  unfold growth blend low poly
  rcases le_total x 3 with h|h
  · linarith only [hx,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8,
      pow_nonneg hx 9,pow_nonneg hx 10,pow_nonneg hx 11,pow_nonneg hx 12,
      pow_nonneg hx 13,pow_nonneg hx 14,pow_nonneg hx 15,pow_nonneg hx 16,
      pow_nonneg hx 17,
      mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 4) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 5) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 6) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 7) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 8) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 9) (sub_nonneg.mpr h)]
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le h
  linarith only [hy,pow_nonneg hy 2,pow_nonneg hy 3,pow_nonneg hy 4,
      pow_nonneg hy 5,pow_nonneg hy 6,pow_nonneg hy 7,pow_nonneg hy 8,
      pow_nonneg hy 9,pow_nonneg hy 10,pow_nonneg hy 11,pow_nonneg hy 12,
      pow_nonneg hy 13,pow_nonneg hy 14,pow_nonneg hy 15,pow_nonneg hy 16,
      pow_nonneg hy 17]

end RationalResponse

end PeriodicFronts
