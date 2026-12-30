module
public import Solutions.FixedVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two sided harmonic bounds for mass at any positive trial pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem mass_le (hp : 0 < p) (hy : y ∈ levels) :
    p * mass f w p (1-y) ≤ volumeFactor y := by
  have he := mass_upper (m := 0) (C := 1/p) (U := fun x => velocity f w x p)
    hy (weight_int hf hw hp) (fun x hx => by
      have hh := (Sweep.product_bounds hf hw (levels_open hx) hp).2.trans (min_le_left _ _)
      rw [add_zero,le_div_iff₀ hp]
      linarith only [hh])
  rw [mass_level _ _ _ (levels_open hy)]
  have hh := mul_le_mul_of_nonneg_left he hp.le
  rw [← mul_assoc p (1/p),mul_one_div_cancel hp.ne',one_mul] at hh
  linarith only [hh]

theorem mass_ge (hp : 0 < p) (hy : y ∈ levels) :
    volumeFactor y - p*JointMass.tariff f*(1-y)^2 ≤ p * mass f w p (1-y) := by
  have hi : IntegrableOn (fun x => (1-x)*(-velocity f w x p)) levels := by
    simp only [mul_neg]
    exact (weight_int hf hw hp).neg
  have he := mass_upper (m := -JointMass.tariff f) (C := -(1/p))
    (U := fun x => -velocity f w x p) hy hi (fun x hx => by
      have hh := Sweep.product_support hf hw (levels_open hx) hp
      rw [← neg_div,le_div_iff₀ hp,JointMass.tariff]
      linarith only [hh])
  simp only [mul_neg,integral_neg] at he
  rw [mass_level _ _ _ (levels_open hy)]
  have hh := mul_le_mul_of_nonneg_left he hp.le
  rw [← mul_assoc p (-(1/p)),mul_neg p,mul_one_div_cancel hp.ne'] at hh
  linarith only [hh]

end FixedTail

end PeriodicFronts
