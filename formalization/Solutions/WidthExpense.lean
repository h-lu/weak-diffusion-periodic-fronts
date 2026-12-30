module
public import Solutions.WidthWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted width estimate in the original exterior energy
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

theorem expansion (hu : 0 < u) (_hy : 0 < y) :
    4*u*((v+y^2/u)/2)^2 = u*v^2 + y^2*(2*v+y^2/u) := by
  field_simp
  ring

theorem mass_expense (hu : 0 < u) (hy : 0 < y) (he : y ≤ u) (hv : v ≤ ρ)
    (hm : u*v^2 ≤ ρ*y^2 * H) :
    4*u*((v+y^2/u)/2)^2 ≤ y^2*(ρ*H + 2*ρ + y) := by
  have hd : y^2/u ≤ y := (div_le_iff₀ hu).mpr (by
    rw [sq]; exact mul_le_mul_of_nonneg_left he hy.le)
  rw [expansion hu hy]
  linarith only [hm,mul_le_mul_of_nonneg_left hv (sq_nonneg y),
    mul_le_mul_of_nonneg_left hd (sq_nonneg y)]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.expense (hy : y ∈ Ico (f.z sLow) 1) :
    let ρ := capLength d
    4*(1+y)*CutCost.expense d f w y ≤ ρ*major ρ a b s t (1-y) + 2*ρ + (1-y) := by
  have hv := outer_mem hf hy
  have hp := press_pos hf hw hv
  have hu := width_mem hn hf hw hy
  have hl := end_cap hn hf hw hp
  have he := (end_mem hn hf hw hp).1
  have hz := sub_pos.mpr hy.2
  have h₁ := add_pos_of_pos_of_nonneg one_pos hv.1
  have hk := Budget.weight hn hf hw h hy
  have hd : |outerWidth d f w y - widthEnd d f w (press f w y)| ≤ capLength d := by
    rw [abs_le]
    exact ⟨by linarith only [hu.1,hl],(sub_le_self _ he.le).trans hu.2.2⟩
  have hx := mass_expense hu.1 hz hu.2.1 hd hk
  dsimp only
  rw [expense_eq hn hf hw hy,CutCost.envelope,← mul_div_assoc,
    div_le_iff₀ (mul_pos h₁ (pow_pos hz 2))]
  linarith only [mul_le_mul_of_nonneg_left hx h₁.le]

end WidthBound

end PeriodicFronts
