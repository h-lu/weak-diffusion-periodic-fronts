module
public import Solutions.MixMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common decay rate for the two spatial points
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

private theorem centered_aux {d e : ℝ} (hδ : 0 ≤ δ) (he : 0 ≤ ε) (hm : 0 ≤ M)
    (h₁ : x ≤ y) (h₂ : y-x ≤ K) (hu : c ≤ M*((1+ε)*(1+δ)))
    (hd : 2*K*δ*(1+ε) ≤ 4*x*(1+ε)+d) (hv : 0 ≤ e) :
    2*(y-x)*c ≤ M*(2*x*(1+ε)+d+2*y*(1+ε)+e) := by
  have hl := mul_le_mul_of_nonneg_left hu (by linarith only [h₁] : 0 ≤ 2*(y-x))
  refine hl.trans ?_
  have hh := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg hδ (by positivity : 0 ≤ 1+ε))
  linarith only [mul_le_mul_of_nonneg_left (show
      2*(y-x)*((1+ε)*(1+δ)) ≤ 2*x*(1+ε)+d+2*y*(1+ε)+e by
    linarith only [hh,hd,hv]) hm]

namespace Envelope
variable (R : Envelope α k K)

theorem offset (he : 0 ≤ ε) (hx : x ∈ openLevels) (hy : y ∈ openLevels)
    (ha : a₀ ∈ Icc k K) (hb : a₁ ∈ Icc k K)
    (hm : 0 ≤ M) (hc : |c| ≤ M*R.P ε 0) :
    2*(a₁*B y-a₀*B x)*c ≤ M*(2*(a₀*B x)*(1+ε)+R.reserve ε x+
      2*(a₁*B y)*(1+ε)+R.reserve ε y) := by
  rw [R.P_origin] at hc
  have ha' := R.elliptic.le.trans ha.1
  have hb' := R.elliptic.le.trans hb.1
  rcases le_total (a₀*B x) (a₁*B y) with h|h
  · apply centered_aux R.small.le he hm h _ ((le_abs_self c).trans hc)
      (R.reserve_edge he hx ha.1) (R.reserve_nonneg he hy)
    exact (sub_le_self _ (mul_nonneg ha' (B_pos hx).le)).trans
      ((mul_le_of_le_one_right hb' (B_le_one _)).trans hb.2)
  have hh : a₀*B x - a₁*B y ≤ K := (sub_le_self _ (mul_nonneg hb' (B_pos hy).le)).trans
    ((mul_le_of_le_one_right ha' (B_le_one _)).trans ha.2)
  linarith only [centered_aux R.small.le he hm h hh ((neg_le_abs c).trans hc)
    (R.reserve_edge he hy hb.1) (R.reserve_nonneg he hx)]

theorem pair_margin (he : 0 ≤ ε) (hx : x ∈ openLevels) (hy : y ∈ openLevels)
    (ha : a₀ ∈ Icc k K) (hb : a₁ ∈ Icc k K)
    (hm : 0 ≤ M) (hc : |c| ≤ M*R.P ε 0) :
    a₀*(M*operator (R.P ε) x - 2*B x*c) + a₁*(M*operator (R.P ε) y + 2*B y*c) ≤
      -(2*R.γ)*M*(R.P ε x+R.P ε y) := by
  linarith only [R.offset he hx hy ha hb hm hc,
    mul_le_mul_of_nonneg_left (R.operator_P_le he hx ha.1) hm,
    mul_le_mul_of_nonneg_left (R.operator_P_le he hy hb.1) hm]

end Envelope

end Mix

end PeriodicFronts
