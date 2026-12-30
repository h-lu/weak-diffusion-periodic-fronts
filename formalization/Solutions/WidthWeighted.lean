module
public import Solutions.WidthGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise control of the weighted squared length difference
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

def major (ρ a b s t y : ℝ) :=
  max (cost a (s*a/ρ) (77/200*ρ) y) (cost b (t*b/ρ) ρ y)

theorem major_nonneg (ρ a b s t y : ℝ) : 0 ≤ major ρ a b s t y :=
  le_trans (nonneg _ _ _ _) (le_max_left _ _)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.weight (hy : y ∈ Ico (f.z sLow) 1) :
    let ρ := capLength d
    let u := outerWidth d f w y
    let l := widthEnd d f w (press f w y)
    u*|u-l|^2 ≤ ρ*(1-y)^2 * major ρ a b s t (1-y) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  have hl := (end_mem hn hf hw hp).1
  have hu := width_mem hn hf hw hy
  have hz := sub_pos.mpr hy.2
  have hr := (cap_spec hn).1.1
  have hd := mul_nonneg hr.le (sq_nonneg (1-y))
  dsimp only
  rcases lt_trichotomy (outerWidth d f w y) (widthEnd d f w (press f w y)) with h₁|h₁|h₁
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h₁)]
    have hh := negative hr hu.1.le (sub_nonneg.mpr h₁.le)
      (by rw [add_sub_cancel]; exact end_cap hn hf hw hp)
      hz h.large h.negSlope h.shrink (Budget.shorter hn hf hw h hy h₁)
    exact hh.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
  · rw [h₁,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg hd (major_nonneg _ _ _ _ _ _)
  rw [abs_of_pos (sub_pos.mpr h₁)]
  have hi := positive hr ⟨hu.1.le,hu.2.2⟩
    ⟨sub_nonneg.mpr h₁.le,(sub_le_self _ hl.le).trans hu.2.2⟩
    hz h.small h.posSlope h.stretch (Budget.longer hn hf hw h hy h₁)
  exact hi.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)

end WidthBound

end PeriodicFronts
