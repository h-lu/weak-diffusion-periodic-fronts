module
public import Solutions.WidthIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the original tail norm by two scalar integrals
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

def total (a b m r : ℝ) := ∫ y in (0:ℝ)..r, cost a b m y

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.norm_sum :
    let ρ := capLength d
    let r := 1-f.z sLow
    8*(2-r)*tailNorm d f w^2 ≤
      ρ*(2-r/2)*(total a (s*a/ρ) (77/200*ρ) r + total b (t*b/ρ) ρ r) +
      2*ρ*(2-r)*r + (1+ρ)*r^2 := by
  let ρ := capLength d
  let r := 1-f.z sLow
  have hz := hf.level low_band
  have hr : 0 < ρ := (cap_spec hn).1.1
  have h₁ := cost_int h.large (div_nonneg (mul_nonneg h.negSlope h.large) hr.le)
    (77/200*ρ) (f.z sLow)
  have h₂ := cost_int h.small (div_nonneg (mul_nonneg h.posSlope h.small) hr.le)
    ρ (f.z sLow)
  have hi := integral_linear (k := 8*(2-r)) (a := ρ*(2-r/2)) (b := 2*ρ*(2-r))
    (c := 2*(1+ρ)) (v := ρ * major ρ a b s t (r/2)) hz
    (expense_int hn hf hw) (h₁.add h₂) (fun y hy => by
      refine le_trans (Budget.centered_bound hn hf hw h hy) ?_
      apply add_le_add_left
      apply add_le_add_left
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left
      · exact max_le (le_add_of_nonneg_right (nonneg _ _ _ _))
          (le_add_of_nonneg_left (nonneg _ _ _ _))
      exact mul_nonneg hr.le (by linarith only [hz.1]))
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂,reflect_cost _ hz.2.le,reflect_cost _ hz.2.le] at hi
  dsimp only [total]
  rw [norm_square hn hf hw]
  dsimp only [r,ρ] at hi
  linarith only [hi]

end WidthBound

end PeriodicFronts
