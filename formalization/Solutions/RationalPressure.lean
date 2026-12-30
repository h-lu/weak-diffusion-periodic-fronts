module
public import Solutions.ObservedCutPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quartic upper bound for the share at every normalized pressure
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

def growth (x : ℝ) := 1+31/100*x+2/25*x^2+3/125*x^3+3/1000*x^4
def major (x : ℝ) := (21/40)/growth x
def low (x : ℝ) := 1+4/125*(x*poly x^2)
def high (x : ℝ) := 1+387/1000*(x*poly x^2)
def blend (x : ℝ) := 1+11/40*x*(1+3/20*x)
def factor (x y : ℝ) := (1+3/20*(x+y))/(blend x*blend y)

theorem growth_one (hx : 0 ≤ x) : 1 ≤ growth x := by
  unfold growth
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4]

theorem major_pos (hx : 0 ≤ x) : 0 < major x :=
  div_pos (by norm_num) (zero_lt_one.trans_le (growth_one hx))

theorem major_le (hx : 0 ≤ x) : major x ≤ 21/40 :=
  div_le_self (by norm_num) (growth_one hx)

theorem low_pos (hx : 0 ≤ x) : 0 < low x := by unfold low; positivity

theorem high_pos (hx : 0 ≤ x) : 0 < high x := by unfold high; positivity

theorem blend_pos (hx : 0 ≤ x) : 0 < blend x := by unfold blend; positivity

theorem factor_pos (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < factor x y :=
  div_pos (by positivity) (mul_pos (blend_pos hx) (blend_pos hy))

theorem share_polynomial (hx : 0 ≤ x) :
    ((x-1)*poly x^2+1)*growth x ≤ 21/40*x*poly x^4 := by
  unfold growth poly
  rcases le_total x 3 with h|h
  · linarith only [hx,pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,
      pow_nonneg hx 5,pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8,
      pow_nonneg hx 9,pow_nonneg hx 10,pow_nonneg hx 11,pow_nonneg hx 12,
      pow_nonneg hx 13,
      mul_nonneg (pow_nonneg hx 2) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 4) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 5) (sub_nonneg.mpr h),
      mul_nonneg (pow_nonneg hx 6) (sub_nonneg.mpr h)]
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le h
  linarith only [hy,pow_nonneg hy 2,pow_nonneg hy 3,pow_nonneg hy 4,
      pow_nonneg hy 5,pow_nonneg hy 6,pow_nonneg hy 7,pow_nonneg hy 8,
      pow_nonneg hy 9,pow_nonneg hy 10,pow_nonneg hy 11,pow_nonneg hy 12,
      pow_nonneg hy 13]

end RationalResponse

end PeriodicFronts
