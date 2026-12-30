module
public import Solutions.EndInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quantitative threshold for the four contributions
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem spread_small (hx : 1000000 ≤ X) (hc : 0 ≤ ρ) (he : exp X * ρ ≤ 9) :
    √(4*spread*ρ) ≤ 1/8 := by
  have hh : 368640 * exp (2*64) ≤ exp X := by
    rw [← sub_add_cancel X (2*64),Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [add_one_le_exp (X-2*64),hx]
  refine (Real.sqrt_le_iff).mpr ⟨by norm_num,?_⟩
  rw [spread,multiplier]
  have hh' := (mul_le_mul_of_nonneg_right hh hc).trans he
  norm_num at hh' ⊢
  linarith only [hh']

variable (h : Distant d f w T) (ht : 1000000 ≤ T)
include h

theorem Distant.second :
    let b := TrialFlow.trial d f w
    |b.second| ≤ 1/8 * b.Ni^2 := by
  have he := EndGap.second h.near h.valid h.speed h.regular
  have hn := h.toRegime.narrow
  rw [h.root] at he
  rw [h.value] at hn
  have hh : T^4 ≤ T^8 := pow_le_pow_right₀ h.one (by decide)
  exact he.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hn,mul_le_mul_of_nonneg_right hh (cap_mem h.near).1]) (sq_nonneg _))

include ht

theorem Distant.tail :
    √(4*spread*capLength d) ≤ 1/8 := by
  have hx : 1000000 ≤ distance (f.z sLow) := by
    rw [h.value]
    exact ht.trans (le_self_pow₀ h.one (by decide))
  exact spread_small hx (cap_mem h.near).1
    (cap_decay h.near h.valid h.speed h.small h.floor)

theorem Distant.first_tiny :
    let b := TrialFlow.trial d f w
    |b.first| ≤ 1/8 * b.Ni^2 :=
  h.first.trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ h.pos).mpr (by linarith only [ht])) (sq_nonneg _))

theorem Distant.third_tiny :
    let b := TrialFlow.trial d f w
    |b.third| ≤ 1/4 * b.Ni * b.No :=
  h.third.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ h.pos).mpr (by linarith only [ht])) (TraceCost.Ni_nonneg d f w))
      (CutCost.No_nonneg d f w))

end EndGap

end PeriodicFronts
