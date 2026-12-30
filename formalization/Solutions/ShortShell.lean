module
public import Solutions.ShortSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform shell minorant at a fixed pressure for large exterior mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow ShellBound WidthBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem shell_price : MassDistance.outerHi (9/10) 1 ≤ 27/25 := by
  apply min_le_of_left_le
  unfold MassDistance.tailAbove MassDistance.tail MassDistance.base MassDistance.weighted
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,Real.log_inv]
  linarith only [Real.log_two_lt_d9]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem cap_test (hg : 6/5 ≤ gap d) : mass f w (9/10) (capLength d) ≤ gap d := by
  have hu := EndGap.cap_mem hn
  have hr : 9/10 ≤ 9/10*Sweep.reach f := by linarith only [Sweep.reach_ge hf]
  have ht := MassDistance.outer_ceiling hf hw (by norm_num) hr hu
    (right_mem_Icc.mpr zero_le_one) hu.2
  linarith only [ht,shell_price,hg]

theorem shell_lower (hg : 6/5 ≤ gap d) (hx : x ∈ Icc (0:ℝ) 1) :
    3/5 ≤ 9/10 * shell f w (9/10) x := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  rcases hx.1.eq_or_lt with hx₀|hx₀
  · rw [← hx₀,shell_zero hf hw hp]
    norm_num
  have hi := Sweep.product_support hf hw (levels_open (EndGap.short_level ⟨hx₀,hx.2⟩)) hp
  rw [strip_B] at hi
  have hv : 0 < 2-x := by linarith only [hx.2]
  have hh := mul_le_mul_of_nonneg_left (reach hn hf hg) (mul_pos hx₀ hv).le
  rw [shell_eq _ _ _ ⟨hx₀,sub_pos.mp hv⟩]
  apply le_of_mul_le_mul_left _ hv
  linarith only [hi,hh,sq_nonneg (x-3/4),sq_nonneg x,hx.1,hx.2]

theorem minorant (hg : 6/5 ≤ gap d) :
    Minorant f w (9/10) (capLength d) (3/5) 0 := by
  intro t ht
  rw [zero_mul,exp_zero,mul_one]
  have hρ := EndGap.cap_mem hn
  exact shell_lower hn hf hw hg ⟨mul_nonneg hρ.1 ht.1,
    (mul_le_of_le_one_right hρ.1 ht.2).trans hρ.2⟩

end ShortCrossing

end PeriodicFronts
