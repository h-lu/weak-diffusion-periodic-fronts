module
public import Solutions.MixKato
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A concave test at the exact exponent of the norm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

def wt (α x : ℝ) := (1-x)^α
def test (α b x : ℝ) := wt α x - wt α b

theorem wt_cont (α : ℝ) : ContinuousOn (wt α) openLevels :=
  ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hx =>
    Or.inl (sub_pos.mpr hx.2).ne')

theorem wt_smooth (α : ℝ) : Smooth (wt α) :=
  (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne (fun _ hx => (sub_pos.mpr hx.2).ne')

theorem wt_deriv (α : ℝ) (hx : x ∈ openLevels) :
    HasDerivAt (wt α) (-α*wt (α-1) x) x := by
  refine (((hasDerivAt_id' x).const_sub 1).rpow_const
    (p := α) (Or.inl (sub_pos.mpr hx.2).ne')).congr_deriv ?_
  unfold wt
  ring

theorem wt_sub (α : ℝ) (hx : x ∈ openLevels) :
    wt (α-1) x = wt α x/(1-x) := Real.rpow_sub_one (sub_pos.mpr hx.2).ne' _

theorem wt_le (ha : 0 ≤ α) (hx : x ∈ levels) : wt α x ≤ 1 :=
  (Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1) ha).trans_eq
    (Real.one_rpow _)

theorem wt_pos (α : ℝ) (hx : x ∈ levels) : 0 < wt α x := weight_pos α hx

theorem test_smooth (α b : ℝ) : Smooth (test α b) := (wt_smooth α).sub contDiffOn_const

theorem test_first (α b : ℝ) (hx : x ∈ openLevels) :
    deriv (test α b) x = -α*wt (α-1) x :=
  ((wt_deriv α hx).sub_const (wt α b)).deriv

theorem test_second (α b : ℝ) (hx : x ∈ openLevels) :
    deriv (deriv (test α b)) x = -α*(1-α)*(wt α x/(1-x)^2) := by
  have he : EqOn (deriv (test α b)) (fun y => -α*wt (α-1) y) openLevels :=
    fun _ hy => test_first α b hy
  rw [he.deriv isOpen_Ioo hx,((wt_deriv (α-1) hx).const_mul (-α)).deriv,
    wt_sub (α-1) hx,wt_sub α hx]
  have hp := sub_pos.mpr hx.2
  field_simp
  ring

theorem test_end (α b : ℝ) : test α b b = 0 := sub_self _

theorem test_nonneg (ha : 0 ≤ α) (hb : b ∈ levels) (hx : x ≤ b) :
    0 ≤ test α b x :=
  sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hb.2.le) (sub_le_sub_left hx 1) ha)

theorem test_le (α : ℝ) (hb : b ∈ levels) (x : ℝ) : test α b x ≤ wt α x :=
  sub_le_self _ (wt_pos α hb).le

theorem test_one (ha : 0 ≤ α) (hb : b ∈ levels) (hx : x ∈ levels) :
    test α b x ≤ 1 := (test_le α hb x).trans (wt_le ha hx)

end Kato

end Mix

end PeriodicFronts
