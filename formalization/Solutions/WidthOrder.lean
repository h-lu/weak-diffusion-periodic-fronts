module
public import Solutions.WidthExpense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotonicity of the rational width costs and the midpoint correction
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cost_anti (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    AntitoneOn (cost a b m) (Ioi 0) := by
  intro x hx y hy hxy
  have hp : 0 < x := hx
  have hq : 0 < y := hy
  have hu : 0 < 1+b*x := by positivity
  exact min_le_min (pow_le_pow_left₀ (div_nonneg ha (by positivity))
    (div_le_div_of_nonneg_left ha hu (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hb))) 2)
    (pow_le_pow_left₀ (div_nonneg hm hq.le) (div_le_div_of_nonneg_left hm hp hxy) 2)

theorem major_anti (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    AntitoneOn (major ρ a b s t) (Ioi 0) := by
  intro x hx y hy hxy
  exact max_le_max
    (cost_anti ha (div_nonneg (mul_nonneg hs ha) hρ)
      (mul_nonneg (by norm_num) hρ) hx hy hxy)
    (cost_anti hb (div_nonneg (mul_nonneg ht hb) hρ) hρ hx hy hxy)

theorem mid_correction {F : ℝ → ℝ} (h : AntitoneOn F (Ioi 0)) (hx : 0 < x) (hr : 0 < r) :
    x * F x ≤ r/2 * F x + (x-r/2)*F (r/2) := by
  rcases le_total x (r/2) with he|he
  · linarith only [mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (h hx (half_pos hr) he))]
  linarith only [mul_nonneg (sub_nonneg.mpr he)
    (sub_nonneg.mpr (h (half_pos hr) hx he))]

end WidthBound

end PeriodicFronts
