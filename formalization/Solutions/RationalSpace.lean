module
public import Solutions.RationalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integral of the clipped bound in the distance from the outer endpoint
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def edge (a c k x : ℝ) := clip a c k (1-x)

theorem edge_int (a c : ℝ) (hk : 0 ≤ k) :
    IntegrableOn (edge a c k) levels := by
  have ht : ContinuousOn (edge a c k) (Icc 0 1) :=
    (clip_cont a c hk).comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => sub_nonneg.mpr hx.2)
  exact (ht.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

theorem edge_total (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 < k) (ht : 0 < t) :
    k*(∫ x in levels, edge a c k x) ≤ budget a c t := by
  unfold levels edge
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  exact clip_total ha hc hk ht zero_le_one

variable (hf : f.Valid d) (h : Caps d f w a c)
include hf h

theorem Caps.edge_bound (hp : 0 < p) (hk : 0 ≤ k) (hs : k ≤ p*reach f) (hy : y ∈ levels) :
    |(TrialFlow.trial d f w).response p y| ≤ edge a c k y * (TrialFlow.trial d f w).Ni := by
  have ht := mul_nonneg (sub_nonneg.mpr hy.2.le) hk
  have hu : (1-y)*k ≤ p*(B y*reach f) := by
    rw [Green.B_split]
    have hj := reach_pos hf
    have hv := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy.2.le)
    linarith only [hv,mul_nonneg (mul_nonneg (mul_nonneg hp.le hj.le)
      (sub_nonneg.mpr hy.2.le)) hy.1]
  exact (h.test p hp y hy).trans (mul_le_mul_of_nonneg_right
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left (mono ht ht hu hu) h.rate)) (Ni_nonneg _ _ _))

end RationalResponse

end PeriodicFronts
