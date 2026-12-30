module
public import Solutions.GridShellTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Choosing the two slopes by rounding down
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {s₀ t₀ j₀ : ℕ}
variable {m₀ c₀ q₀ x₀ l₀ : ℕ}
variable {K : ShellTest}

def ShellTest.inward (K : ShellTest) : ℕ :=
  min (point 136500) (downRate (base+K.rate) 1 2)

def ShellTest.outward (K : ShellTest) : ℕ := downDiv K.rate (2*base+K.rate)

theorem ShellTest.shrink (K : ShellTest) :
    WidthBound.Shrink (val K.rate) (val K.inward) := by
  apply ScaledTail.neg_slope (nn _) (nn _)
  · have hi := (mono (min_le_right (point 136500) _)).trans (low_rate (base+K.rate) 1 2)
    rw [add,one,Nat.cast_one,Nat.cast_ofNat] at hi
    unfold inward
    linarith only [hi]
  have hi := mono (min_le_left (point 136500) (downRate (base+K.rate) 1 2))
  exact hi.trans ((single _).trans_le (by norm_num))

theorem ShellTest.stretch (K : ShellTest) :
    WidthBound.Stretch (val K.rate) (val K.outward) := by
  apply WidthBound.stretch (nn _) (nn _)
  have hi := lo_div K.rate (2*base+K.rate)
  rw [add,factor,one,Nat.cast_ofNat,mul_one] at hi
  exact (le_div_iff₀ (add_pos_of_pos_of_nonneg two_pos (nn K.rate))).mp hi

end Grid

end PeriodicFronts
