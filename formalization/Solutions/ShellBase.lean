module
public import Solutions.ShellNumeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform exponential minorant at the explicit comparison pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShellBound
open TrialFlow FixedTail
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem base_factor (hn : Near d) (hf : f.Valid d) :
    factor * (basePrice d * capLength d * Sweep.reach f) ≤ 27/10 := by
  rw [base_identity hn,factor]
  have hs := (cap_spec hn).1.1
  linarith only [mul_pos hs (Sweep.reach_pos hf),Observation.reach_lt hn hf]

theorem base_minorant (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    Minorant f w (basePrice d) (capLength d) (1/58) 4 := by
  have hρ := EndGap.cap_mem hn
  apply minorant_of_exp hf hw (base_pos hn) hρ (base_factor hn hf)
    (u := 0) (s := 0) (a := 0) le_rfl
  · exact add_nonneg (mul_nonneg (decay_pos (by norm_num) hρ.2) hρ.1) (by positivity)
  · norm_num
  · unfold decay
    linarith only [hρ.1]
  apply trunc_test <;> norm_num [trunc,factor]

theorem base_amount (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (ha : 0 ≤ a) (hb : b ≤ capLength d) (hab : a ≤ b) :
    (b-a) * exp (2*((b-a)/capLength d)) ≤ 58 * basePrice d *
      (mass f w (basePrice d) b - mass f w (basePrice d) a) := by
  have hi := length_bound hf hw (base_pos hn) (Ioo_subset_Ioc_self (cap_spec hn).1)
    (by norm_num : (0:ℝ) ≤ 1/58) (by norm_num) (base_minorant hn hf hw) ha hb hab
  rw [show (4:ℝ)/2 = 2 by norm_num] at hi
  linarith only [hi]

end ShellBound

end PeriodicFronts
