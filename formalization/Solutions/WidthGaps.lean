module
public import Solutions.WidthBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass data at the two lengths with the actual exterior pressure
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.shorter (hy : y ∈ Ico (f.z sLow) 1)
    (he : outerWidth d f w y < widthEnd d f w (press f w y)) :
    let v := widthEnd d f w (press f w y) - outerWidth d f w y
    v * exp (c/2*(v/capLength d)) ≤ a*(1-y) := by
  have hp := press_pos hf hw (outer_mem hf hy)
  have hu := width_mem hn hf hw hy
  have hl := end_cap hn hf hw hp
  have hi := length_bound hf hw h.price (Ioo_subset_Ioc_self (cap_spec hn).1) h.density.le
    h.rate h.floor hu.1.le hl he.le
  have hj := mul_le_mul_of_nonneg_left (FixedTail.deficit hn hf hw hp h.price h.cap hy he)
    h.price.le
  have ht := hi.trans (hj.trans (h.excess y hy))
  dsimp only
  apply le_of_mul_le_mul_left _ h.density
  linarith only [ht]

theorem Budget.longer (hy : y ∈ Ico (f.z sLow) 1)
    (he : widthEnd d f w (press f w y) < outerWidth d f w y) :
    let v := outerWidth d f w y - widthEnd d f w (press f w y)
    v * exp (c/2*(v/capLength d)) ≤ b*(1-y) := by
  have hx := outer_mem hf hy
  have hp := press_pos hf hw hx
  have hu := width_mem hn hf hw hy
  have hl := end_mem hn hf hw hp
  have hi := length_bound hf hw h.price (Ioo_subset_Ioc_self (cap_spec hn).1) h.density.le
    h.rate h.floor hl.1.le hu.2.2 he.le
  have hj := FixedTail.surplus hn hf hw hp h.price h.cap (Ico_subset_Icc_self hy) he
  have ht := hi.trans (hj.trans (UpperPrice.actual_excess hf hw hx))
  dsimp only
  apply le_of_mul_le_mul_left _ h.density
  linarith only [ht,mul_le_mul_of_nonneg_right h.surplus (sub_nonneg.mpr hy.2.le)]

end WidthBound

end PeriodicFronts
