module
public import Solutions.CappedExponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering a genuine finite exponential weight from all bounded tests
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

def zone (d ν r : ℝ) := {z | ν*|z-d| ≤ r}

theorem zones (d ν : ℝ) : AECover volume atTop (zone d ν) := by
  refine ⟨Eventually.of_forall fun z => eventually_ge_atTop _,fun i => ?_⟩
  exact isClosed_le (by fun_prop : Continuous (fun z => ν*|z-d|)) continuous_const
    |>.measurableSet

theorem mass_zone (hν : 0 ≤ ν) (p q : X d) (r : ℝ) :
    IntegrableOn (mass ν p q) (zone d ν r) ∧
      hDist p q + (∫ z in zone d ν r, mass ν p q z) ≤ 2*exp r*gapAt ν r p q := by
  let f := fun z => 2*exp r * (cut ν r (z-d) * |deltaN p q z|)
  have hi : Integrable f := (bulk_int _ _ _ _).const_mul _
  have hs := (zones d ν).measurableSet r
  have hn : ∀ᵐ z ∂volume.restrict (zone d ν r), mass ν p q z ≤ f z := by
    filter_upwards [ae_restrict_mem hs] with z hz
    unfold f mass exponential
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cut_rescale hν hz) (abs_nonneg _)
  have hm : IntegrableOn (mass ν p q) (zone d ν r) :=
    hi.integrableOn.mono_nonneg (mass_meas ν p q).aestronglyMeasurable
      (Eventually.of_forall (mass_nonneg _ _ _)) hn
  have he := (integral_mono_ae hm hi.integrableOn hn).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun z =>
      mul_nonneg (by positivity) (mul_nonneg (cut_pos _ _ _).le (abs_nonneg _))))
  refine ⟨hm,?_⟩
  dsimp only [f] at he
  rw [integral_const_mul] at he
  rw [gapAt,mul_add,← mul_assoc (2*exp r),mul_assoc 2 (exp r) (exp (-r)),
    ← Real.exp_add,add_neg_cancel,exp_zero,mul_one]
  exact add_le_add (le_mul_of_one_le_left (hDist_nonneg _ _) (by norm_num)) he

theorem recover (hν : 0 ≤ ν) (hg : ∀ r : ℝ, gapAt ν r p q ≤ exp (-r) * C) :
    weighted (exponential d ν) p q ≤ ENNReal.ofReal (2*C) := by
  have hh (r : ℝ) : ∫ z in zone d ν r, mass ν p q z ≤ 2*C-hDist p q := by
    have he := (mass_zone hν p q r).2.trans (mul_le_mul_of_nonneg_left (hg r) (by positivity))
    rw [← mul_assoc,mul_assoc 2,← exp_add,add_neg_cancel,exp_zero,mul_one] at he
    linarith only [he]
  have hcov := zones d ν
  have hi := hcov.integrable_of_integral_bounded_of_nonneg_ae (2*C-hDist p q)
    (fun r => (mass_zone hν p q r).1) (Eventually.of_forall (mass_nonneg _ _ _))
    (Eventually.of_forall hh)
  have hv := (finite_iff _ _ _).mpr hi
  have hfin := le_of_tendsto (hcov.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall hh)
  rw [← ENNReal.ofReal_toReal hv.ne,physical_value hv]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hfin])

end Attract

end PeriodicFronts
