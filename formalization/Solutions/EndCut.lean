module
public import Solutions.EndIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass at a capped length and its comparison pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def test (d p : ℝ) := min p (8/capLength d)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn

theorem cap_mem : capLength d ∈ Icc (0:ℝ) 1 :=
  Ioo_subset_Icc_self (cap_spec hn).1

theorem test_pos (hp : 0 < p) : 0 < test d p :=
  lt_min hp (div_pos (by norm_num) (cap_spec hn).1.1)

theorem test_small (p : ℝ) : test d p * capLength d ≤ 8 :=
  (le_div_iff₀ (cap_spec hn).1.1).mp (min_le_right _ _)

omit hn in
theorem test_le (d p : ℝ) : test d p ≤ p := min_le_left _ _

theorem cap_criterion (hg : gap d ≤ 1/2) (hp : 8 ≤ p*capLength d) :
    2 * capLength d ≤ p * gap d := by
  apply le_of_mul_le_mul_right _ (cap_spec hn).1.1
  linarith only [cap_sq hn hg,mul_le_mul_of_nonneg_right hp hn.1.le]

include hf hw

theorem test_cases (hg : gap d ≤ 1/2) (hp : 0 < p) :
    test d p = p ∨ mass f w (test d p) (capLength d) ≤ gap d := by
  rcases le_total p (8/capLength d) with h|h
  · exact Or.inl (min_eq_left h)
  right
  have he : test d p * capLength d = 8 := by
    rw [test,min_eq_right h,div_mul_cancel₀ _ (cap_spec hn).1.1.ne']
  exact le_of_mul_le_mul_left
    ((scaled_mass_upper hf hw (test_pos hn hp) (cap_mem hn)).trans
      (cap_criterion hn hg he.ge)) (test_pos hn hp)

theorem priced (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    mass f w p ((TrialFlow.trial d f w).W y p) =
      min (mass f w p (capLength d))
        (mass f w p (1-y) + (gap d - actualMass f (1-y))) := by
  have hr := raw_closed hn hf hw hp hy
  have hc := short_strip (cap_mem hn)
  have hm := (mass_inc hf hw hp).monotoneOn
  rw [W_eq,← hr.2]
  rcases le_total (capLength d) (TrialFlow.raw d f w y p) with h|h
  · rw [min_eq_left h,min_eq_left (hm hc (Ioo_subset_Ico_self hr.1) h)]
  rw [min_eq_right h,min_eq_right (hm (Ioo_subset_Ico_self hr.1) hc h)]

end EndGap

end PeriodicFronts
