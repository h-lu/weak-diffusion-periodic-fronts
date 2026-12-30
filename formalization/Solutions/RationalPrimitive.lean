module
public import Solutions.RationalPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An elementary primitive of the pressure decay function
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

def primitive (x : ℝ) := x*(1+3/20*x)/blend x

theorem symmetric (x y : ℝ) : factor x y = factor y x := by
  rw [factor,factor,add_comm x,mul_comm (blend x)]

theorem difference (hx : 0 ≤ x) (hy : 0 ≤ y) :
    primitive y - primitive x = (y-x)*factor x y := by
  have h := blend_pos hx
  have k := blend_pos hy
  unfold primitive factor
  field_simp
  unfold blend
  ring

theorem left (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ u) : factor u y ≤ factor x y := by
  have hj := blend_pos hy
  have hh := blend_pos hx
  have hi := blend_pos (hx.trans h)
  have he : (1+3/20*(u+y)) * blend x ≤ (1+3/20*(x+y)) * blend u := by
    have hu := hx.trans h
    have hb : 0 ≤ 11/40*(1+3/20*y)*(1+3/20*(u+x)) + 11/40*(3/20)^2*u*x - 3/20 := by
      linarith only [hu,hx,hy,mul_nonneg hy hu,mul_nonneg hy hx,mul_nonneg hu hx]
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr h) hb]
  unfold factor
  rw [div_le_div_iff₀ (mul_pos hi hj) (mul_pos hh hj)]
  linarith only [mul_le_mul_of_nonneg_right he hj.le]

theorem mono (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ u) (k : y ≤ v) :
    factor u v ≤ factor x y := by
  refine (left hx (hy.trans k) h).trans ?_
  rw [symmetric x v,symmetric x y]
  exact left hy hx k

theorem factor_one (hx : 0 ≤ x) (hy : 0 ≤ y) : factor x y ≤ 1 :=
  (mono le_rfl le_rfl hx hy).trans_eq (by norm_num [factor,blend])

theorem deriv (hx : 0 < x) : HasDerivAt primitive (factor x x) x := by
  have hc : ContinuousAt (factor x) x := by
    have hi := blend_pos hx.le
    unfold factor blend at *
    fun_prop (disch := positivity)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy h
  have hu := sub_ne_zero.mpr (show y ≠ x from hy)
  rw [slope_def_field,difference hx.le (show 0 < y from h).le,mul_div_cancel_left₀ _ hu]

end RationalResponse

end PeriodicFronts
