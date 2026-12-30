module
public import Solutions.HighLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Combining local pressure tests on a spatial panel
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {J L : ℝ}

open Residual

variable (h : Limits d f w X H s J c)
include h

theorem Limits.project (hu : u ≤ s*B r) (hy : y ∈ Ico 0 (f.z sLow)) (he : y ≤ r) :
    u ≤ TrialFlow.project d f w*(B y*Sweep.reach f) :=
  hu.trans (compare_end (TrialFlow.short (h.zone.valid.level low_band) hy) he h.scale
    (h.support.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Sweep.reach_pos h.zone.valid).le)))

theorem Limits.panel (hl : l ≤ r) (hr : r ≤ 1)
    (ht : 0 ≤ t) (ha : Front l t) (hb : Back r t) (hL : 0 ≤ L)
    (hh : X/4+t ≤ L^2)
    (hu : 0 ≤ u) (hu' : u ≤ s*B r)
    (hk : k ∈ Ico 0 1) (hk' : Floor r k) (hv : 0 ≤ v) (hv' : v ≤ gainAt k)
    (h₁ : (r-l)*(L*min J (c*RationalResponse.factor u v)) ≤ a)
    (h₂ : (r-l)*(c*RationalResponse.factor u u) ≤ b) :
    Block d f w H l r a b := by
  have hz := h.zone
  have hs := h.limit
  refine ⟨hz.first_box h.caps hl ht ha hb hL (by linarith only [hh,hs]) hu hv
    (fun _ => h.project hu') (fun _ => hz.gain hk hk' hv') h₁,?_,
    hz.third_box h.caps hz.low_pos (order d f w) hl hr hu
      (fun _ hy he => hu'.trans (compare_end hy he h.scale h.support)) h₂⟩
  intro hp
  refine hz.first_box h.caps hl (t := 7/10) (by norm_num) (Or.inr le_rfl)
    (Or.inr (Or.inr le_rfl)) h.height (by linarith only [hs,h.variation]) hu hu
    (fun _ => h.project hu') ?_ ?_
  · intro y hy hy'
    have hi := TrialFlow.short (hz.valid.level low_band) hy
    exact (h.project hu' hy hy').trans (mul_le_mul_of_nonneg_right
      (CutCost.project_above hz.valid hz.speed hp (Ico_subset_Icc_self hy))
      (mul_pos (B_pos (levels_open hi)) (Sweep.reach_pos hz.valid)).le)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_right _ _) h.height) (sub_nonneg.mpr hl)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ h.height

end HighZone

end PeriodicFronts
