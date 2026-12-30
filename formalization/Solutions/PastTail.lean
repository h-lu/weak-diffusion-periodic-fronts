module
public import Solutions.PastMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tail control of the cumulative difference and of the original norm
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

theorem tail_bulk (hν : 0 ≤ ν) {S : Set ℝ} (hS : MeasurableSet S)
    (hr : ∀ z ∈ S, r ≤ ν*|z-d|) (p q : X d) :
    (∫ z in S, |deltaN p q z|) ≤ 2*bulk ν r p q := by
  have hh := (bulk_int ν r p q).const_mul 2
  rw [bulk,← integral_const_mul]
  refine (integral_mono_ae (density_gap p q).integrableOn hh.integrableOn ?_).trans
    (setIntegral_le_integral hh
      (Eventually.of_forall fun z => mul_nonneg (by norm_num)
        (mul_nonneg (cut_pos _ _ _).le (abs_nonneg _))))
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (by linarith only [cut_ge_half hν (hr _ hz)])

theorem bulk_le_gap (ν r : ℝ) (p q : X d) : bulk ν r p q ≤ gapAt ν r p q :=
  bulk_anti le_rfl ν p q

theorem dist_gap (hν : 0 ≤ ν) (p q : X d) : dist p q ≤ 2*gapAt ν 0 p q := by
  have hh := tail_bulk (r := 0) hν MeasurableSet.univ
    (fun z _ => mul_nonneg hν (abs_nonneg (z-d))) p q
  rw [setIntegral_univ] at hh
  rw [dist_as_sum,gapAt,neg_zero,exp_zero]
  linarith only [hh,hDist_nonneg p q]

theorem primitive_tail (hν : 0 ≤ ν) (p q : X d) (x : ℝ) :
    |primitiveGap p q x| ≤ 8*gapAt ν (ν*|x-d|) p q := by
  have he : |cumulative p x - cumulative q x| ≤ 2*bulk ν (ν*|x-d|) p q := by
    rcases le_total x d with hx|hx
    · rw [cumulative_left]
      refine abs_integral_le_integral_abs.trans (tail_bulk hν measurableSet_Iic ?_ _ _)
      intro z hz
      change z ≤ x at hz
      apply mul_le_mul_of_nonneg_left _ hν
      rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr (hz.trans hx))]
      exact neg_le_neg (sub_le_sub hz le_rfl)
    rw [cumulative_right,abs_neg]
    refine abs_integral_le_integral_abs.trans (tail_bulk hν measurableSet_Ioi ?_ _ _)
    intro z hz
    change x < z at hz
    apply mul_le_mul_of_nonneg_left _ hν
    rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (hx.trans hz.le))]
    exact sub_le_sub hz.le le_rfl
  rw [primitiveGap,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [he,bulk_le_gap ν (ν*|x-d|) p q]

end PastFlow

end Attract

end PeriodicFronts
