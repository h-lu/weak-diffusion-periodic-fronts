module
public import Solutions.GridBandConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Power and square root bounds for a grid interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

def Band.pow (P : Band) (n : ℕ) : Band :=
  Nat.rec 1 (fun _ Q => Q*P) n

theorem Hit.pow (hp : Hit P x) (n : ℕ) : Hit (P.pow n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact exact_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Hit.root (hp : Hit P x) (h₁ : upMul Q.lo Q.lo ≤ P.lo)
    (h₂ : P.hi ≤ downMul Q.hi Q.hi) : Hit Q (√x) := by
  refine ⟨?_, (sqrt_le_iff.mpr ⟨Grid.nn _,?_⟩)⟩
  · apply le_sqrt_of_sq_le
    rw [_root_.sq]
    exact (hi_mul _ _).trans (hp.lower h₁)
  rw [_root_.sq]
  exact (hp.upper h₂).trans (lo_mul _ _)

theorem Hit.root_upper (hp : Hit P x) (h : P.hi ≤ downMul n n) :
    √x ≤ val n := by
  refine sqrt_le_iff.mpr ⟨Grid.nn _,?_⟩
  rw [_root_.sq]
  exact (hp.upper h).trans (lo_mul _ _)

theorem Hit.root_lower (hp : Hit P x) (h : upMul n n ≤ P.lo) :
    val n ≤ √x := by
  apply le_sqrt_of_sq_le
  rw [_root_.sq]
  exact (hi_mul _ _).trans (hp.lower h)

theorem Hit.quot (hp : Hit P x) (n : ℕ) :
    Hit (P.scale 1 n) (x/n) := by
  simpa only [Nat.cast_one,mul_one_div] using hp.scale 1 n

end Grid

end PeriodicFronts
