module
public import Solutions.ShellMidpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower mass increments in terms of length alone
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem length_bound (hp : 0 < p) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (h : Minorant f w p ρ m c)
    (ha : 0 ≤ a) (hb : b ≤ ρ) (hab : a ≤ b) :
    m * (b-a) * exp (c/2*((b-a)/ρ)) ≤ p * (mass f w p b - mass f w p a) := by
  refine le_trans ?_ (midpoint hf hw hp hρ hm h ha hb hab)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm (sub_nonneg.mpr hab))
  apply exp_le_exp.mpr
  have hs := hρ.1
  have hu : (b-a)/(2*ρ) ≤ 1-(a+b)/(2*ρ) := by
    field_simp
    linarith only [hb]
  refine le_trans (b := c*((b-a)/(2*ρ))) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left hu hc

theorem length_uniform (hp : 0 < p) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (h : Minorant f w p ρ m c)
    (ha : 0 ≤ a) (hb : b ≤ ρ) (hab : a ≤ b) :
    m * (b-a) ≤ p * (mass f w p b - mass f w p a) := by
  have hh := sub_nonneg.mpr hab
  have hs := hρ.1
  exact (le_mul_of_one_le_right (mul_nonneg hm hh) (one_le_exp_iff.mpr
    (mul_nonneg (div_nonneg hc zero_le_two) (div_nonneg hh hs.le)))).trans
    (length_bound hf hw hp hρ hm hc h ha hb hab)

end ShellBound

end PeriodicFronts
