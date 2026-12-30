module
public import Solutions.EndCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Center pressure is comparable to distance near the open end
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

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem center_lower (hg : gap d ≤ 1/2) (h : ∀ x ∈ levels, 1/5 ≤ press f w x)
    (hx : 100 ≤ distance (f.z sLow)) :
    distance (f.z sLow) ≤ 20*center d f w := by
  have hy := pivot_mem hn hf hw
  have he : (1 - pivot d f w)^2 ≤ 40 * (1-f.z sLow) := by
    have hl := pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (pivot_cap hn hf hw) 2
    linarith only [hl,cap_sq hn hg,gap_le hf hw h]
  linarith only [log_compare hy (hf.level low_band) he,hx,(pivot_window hn hf hw hg).1]

theorem center_upper (hg : gap d ≤ 1/2) (h : ∀ x ∈ levels, 1/5 ≤ press f w x)
    (hx : 100 ≤ distance (f.z sLow)) :
    center d f w ≤ 12*distance (f.z sLow) := by
  have hc : 1/5 ≤ center d f w := by
    linarith only [center_lower hn hf hw hg h hx,hx]
  have he : (1-f.z sLow)^2 ≤ 40 * (1-pivot d f w) := by
    linarith only [gap_lower hn hf hg,pivot_length hn hf hw,
      mul_le_mul_of_nonneg_right hc hn.1.le]
  linarith only [log_compare (hf.level low_band) (pivot_mem hn hf hw) he,hx,
    (pivot_window hn hf hw hg).2]

end EndGap

end PeriodicFronts
