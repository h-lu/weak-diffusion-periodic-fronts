module
public import Solutions.ShareProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Order and exact integration of the share majorant
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShareBound
open TrialFlow Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem left (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ u) : average u y ≤ average x y := by
  have hj := denom_pos hy
  have hh := denom_pos hx
  have hi := denom_pos (hx.trans h)
  have he : (1+7/40*(u+y)) * denom x ≤ (1+7/40*(x+y)) * denom u := by
    have hu := hx.trans h
    have hb : 0 ≤ 33/100*(1+7/40*y)*(1+7/40*(u+x)) + 33/100*(7/40)^2*u*x - 7/40 := by
      linarith only [hu,hx,hy,mul_nonneg hy hu,mul_nonneg hy hx,mul_nonneg hu hx]
    unfold denom
    linarith only [mul_nonneg (sub_nonneg.mpr h) hb]
  unfold average
  rw [div_le_div_iff₀ (mul_pos hi hj) (mul_pos hh hj)]
  linarith only [mul_le_mul_of_nonneg_right he hj.le]

theorem mono (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ u) (k : y ≤ v) :
    average u v ≤ average x y := by
  refine (left hx (hy.trans k) h).trans ?_
  rw [average_comm x v,average_comm x y]
  exact left hy hx k

theorem cap (hx : 0 ≤ x) (hy : 0 ≤ y) : average x y ≤ 21/40 := by
  exact (mono le_rfl le_rfl hx hy).trans_eq (by norm_num [average,denom])

theorem deriv_primitive (hx : 0 < x) : HasDerivAt primitive (average x x) x := by
  have hc : ContinuousAt (average x) x := by
    have hi := denom_pos hx.le
    unfold average denom at *
    fun_prop (disch := positivity)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy h
  have hu := sub_ne_zero.mpr (show y ≠ x from hy)
  rw [slope_def_field,primitive_sub hx.le (show 0 < y from h).le,mul_div_cancel_left₀ _ hu]

end ShareBound

end PeriodicFronts
