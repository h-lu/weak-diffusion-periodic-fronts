module
public import Solutions.ShellExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Transferring a supported exponent to an exponential minorant on the whole interval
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

def Minorant (f : Shape) (w : ℝ → ℝ) (p ρ m c : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, m * exp (c*(1-t)) ≤ p * shell f w p (ρ*t)

theorem compare_exp (hm : factor*m*exp (a+c) ≤ 1) (t : ℝ) :
    factor*(m*exp (c*(1-t))) ≤ exp (-a-c*t) := by
  have he := mul_le_mul_of_nonneg_right hm (exp_pos (-a-c*t)).le
  rw [one_mul,mul_assoc (factor*m),← exp_add,show a+c+(-a-c*t) = c*(1-t) by ring,
    mul_assoc] at he
  exact he

theorem minorant_of_exp (hf : f.Valid d) (hw : Speed w)
    (hp : 0 < p) (hρ : ρ ∈ Icc (0:ℝ) 1) (hh : factor*(p*ρ*Sweep.reach f) ≤ l)
    (hu : 0 ≤ u) (hv : u ≤ decay l ρ * ρ + ρ^2/8)
    (ha : u*s^2 ≤ a) (hc : 2*decay l ρ - ρ/2 ≤ c+2*u*s)
    (hm : factor*m*exp (a+c) ≤ 1) :
    Minorant f w p ρ m c := by
  intro t ht
  apply le_of_mul_le_mul_left _ factor_pos
  have he := exponent_support hp (Sweep.reach_pos hf) hρ ht hh hu hv ha hc
  exact (compare_exp hm t).trans ((exp_le_exp.mpr he).trans (shell_lo hf hw (scaled hρ ht) hp))

theorem Minorant.weaken (h : Minorant f w p ρ m c) (ha : 0 ≤ a) (hm : a ≤ m) (hb : b ≤ c) :
    Minorant f w p ρ a b := by
  intro t ht
  exact (mul_le_mul hm (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.2)))
    (exp_pos _).le (ha.trans hm)).trans (h t ht)

end ShellBound

end PeriodicFronts
