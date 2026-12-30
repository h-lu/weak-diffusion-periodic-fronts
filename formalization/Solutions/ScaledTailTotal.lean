module
public import Solutions.ScaledTailQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling the optimizer before bounding the interval cost
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {A₀ B₀ u₀ v₀ : ℝ}

open WidthBound

theorem scale_identity (hr : 0 < r) (hρ : 0 < ρ) (x a s : ℝ) :
    2*(a/ρ)*x - (s*(a/ρ)/ρ+1/r)*x^2 =
      2*a*(x/ρ) - (s*a+ρ^2/r)*(x/ρ)^2 := by
  field_simp

theorem TailTest.total (h : TailTest a s m l r t)
    (ha : 0 < a) (hs : 0 ≤ s) (hm : 0 < m) (hl : 0 < l)
    (hρ : l ≤ ρ) (hu : 0 < u) (hur : u ≤ r) :
    WidthBound.total (a/ρ) (s*(a/ρ)/ρ) (m*ρ) u ≤ t := by
  have hp := hl.trans_le hρ
  obtain ⟨x,hx,he⟩ := total_quadratic (div_pos ha hp)
    (by positivity : 0 ≤ s*(a/ρ)/ρ) (mul_pos hm hp) hu
  rw [scale_identity hu hp] at he
  have hi : x/ρ ∈ Icc 0 m := ⟨div_nonneg hx.1 hp.le,(div_le_iff₀ hp).mpr hx.2⟩
  have hh : l^2/r ≤ ρ^2/u :=
    (div_le_div_of_nonneg_left (sq_nonneg l) hu hur).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl.le hρ 2) hu.le)
  exact he.trans ((sub_le_sub_left
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) (sq_nonneg _)) _).trans
    (h.local_bound hl (hu.trans_le hur) hs ha.le hi))

end ScaledTail

end PeriodicFronts
