module
public import Solutions.ShortAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Using the exterior average in the simultaneous mass estimate
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShortCrossing
open TrialFlow JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def allowance (d : ℝ) (f : Shape) :=
  2 * limit d * JointMass.amount d f - JointMass.amount d f^2/(1-f.z sLow)

variable (hn : Near d) (hf : f.Valid d)
    (hc : ∀ y ∈ Ico (f.z sLow) 1, JointMass.density f y ≤ C)
include hn hf hc

theorem average_sq (ha : ∀ y ∈ Ico (f.z sLow) 1, JointMass.average f y ≤ limit d/2) :
    4*(∫ x in Ico (f.z sLow) 1, JointMass.average f x ^ 2) ≤ allowance d f := by
  have hz := hf.level low_band
  have hi := (density_int hf).mono_set (Ico_subset_Ico_left hz.1)
  have he := setIntegral_mono_on (product_int hn hf hc) (hi.const_mul (limit d))
    measurableSet_Ico (by
      intro x hx
      linarith only [mul_le_mul_of_nonneg_right (ha _ hx) (density_pos hf (outer_mem hf hx)).le])
  rw [integral_const_mul,← tail_eq hf hz] at he
  have hj := potential_diff hn hf hc
  rw [show JointMass.rate f = fun x => JointMass.average f x ^ 2 -
      2 * JointMass.density f x * JointMass.average f x from rfl,
    integral_sub (average_sq_int hn hf hc) (product_int hn hf hc),JointMass.potential] at hj
  have ht : JointMass.amount d f = 2*JointMass.tail f (f.z sLow) := (tail_crossing hf).symm
  rw [allowance,ht,mul_pow,mul_div_assoc]
  linarith only [he,hj]

theorem pull_bound (hw : Speed w) (hr : Regular f w)
    (ha : ∀ y ∈ Ico (f.z sLow) 1, JointMass.average f y ≤ limit d/2) :
    4*ratio d (f.z sLow) * (∫ x in Ico (f.z sLow) 1, pull f w x)^2 ≤
      allowance d f*(TrialFlow.trial d f w).No^2 := by
  have hu := ratio_pos hn (hf.level low_band)
  have hm : (∫ x in Ico (f.z sLow) 1, pull f w x)^2 ≤ (TrialFlow.trial d f w).No^2 *
      ((∫ x in Ico (f.z sLow) 1, JointMass.average f x ^ 2)/ratio d (f.z sLow)) := by
    refine TraceCost.completing (sq_nonneg _) fun l => ?_
    have hi := (outside_int hn hf hw hr).const_mul (l^2)
    have hj := (average_sq_int hn hf hc).div_const (ratio d (f.z sLow))
    have he := setIntegral_mono_on ((pull_int hn hf hr hc).const_mul (2*l))
      (hi.add hj) measurableSet_Ico (fun _ hx => JointMass.pair hn hf hw hx l)
    simp only [Pi.add_apply] at he
    rwa [integral_const_mul,integral_add hi hj,integral_const_mul,integral_div,
      ← outside_square hn hf hw] at he
  rw [← mul_div_assoc,le_div_iff₀ hu] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right (average_sq hn hf hc ha)
    (sq_nonneg (TrialFlow.trial d f w).No)]

end ShortCrossing

end PeriodicFronts
