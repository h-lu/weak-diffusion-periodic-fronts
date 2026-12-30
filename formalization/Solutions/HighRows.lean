module
public import Solutions.HighDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rectangle inequalities for the pressure response and primitive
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

open Residual

variable (h : Zone d f w)
include h

theorem Zone.first_box (hc : RationalResponse.Caps d f w a c) (hl : l ≤ r)
    (ht : 0 ≤ t) (ha : Front l t) (hb : Back r t) (hH : 0 ≤ H)
    (hh : distance (f.z sLow)/4+t ≤ H^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : ∀ y ∈ Ico 0 (f.z sLow), y ≤ r → u ≤ TrialFlow.project d f w * (B y*Sweep.reach f))
    (hv' : ∀ y ∈ Ico 0 (f.z sLow), y ≤ r → v ≤ press f w y * (B y*Sweep.reach f))
    (hC : (r-l)*(H*min a (c*RationalResponse.factor u v)) ≤ C) :
    Cell (firstRow d f w) (f.z sLow) ((TrialFlow.trial d f w).Ni^2) l r C := by
  have hn := le_min hc.flat (mul_nonneg hc.rate (RationalResponse.factor_pos hu hv).le)
  refine rectangle (first_int h.valid h.speed) (sq_nonneg _) hl (mul_nonneg hH hn) ?_ hC
  intro y hy hey
  have hi := Ni_nonneg d f w
  have hd := h.difference (Ico_subset_Icc_self hy) (Ico_subset_Icc_self hey) ht ha hb hH hh
  refine (joint_row hc h.valid h.speed (TrialFlow.short (h.valid.level low_band) hy)
    hu hv (hu' _ hy hey.2.le) (hv' _ hy hey.2.le)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hn) hi).trans_eq (by ring)

theorem Zone.third_box (hc : RationalResponse.Caps d f w a c)
    (hp : 0 < p) (he : p ≤ q) (hl : l ≤ r) (hr : r ≤ 1)
    (hu : 0 ≤ u) (hs : ∀ y ∈ levels, y ≤ r → u ≤ p*(B y*Sweep.reach f))
    (hC : (r-l)*(c*RationalResponse.factor u u) ≤ C) :
    Cell (piece d f w p q) 1 ((q-p)*(TrialFlow.trial d f w).Ni) l r C := by
  let k := min (capLength d) (p*gap d/2)
  have hk : 0 < k := lt_min (cap_spec h.near).1.1 (half_pos (mul_pos hp h.near.1))
  have hu' : k ∈ Icc 0 (capLength d) := ⟨hk.le,min_le_left _ _⟩
  have hv : k ∈ Icc (0:ℝ) 1 := ⟨hk.le,hu'.2.trans (cap_spec h.near).1.2.le⟩
  refine Residual.third_box h.near h.valid h.speed hc hp he hk ?_ hl hr hu hu hs ?_ ?_
  · intro t ht
    have ht' := hp.trans_le ht.1
    refine ObservedCut.width_of_mass h.near h.valid h.speed ht' hu'
      (le_of_mul_le_mul_left ((scaled_mass_upper h.valid h.speed ht' hv).trans ?_) ht')
    linarith only [mul_le_mul_of_nonneg_right ht.1 h.near.1.le,
      show k ≤ p*gap d/2 from min_le_right _ _]
  · intro y hy hy'
    exact (hs _ hy hy').trans (mul_le_mul_of_nonneg_right he
      (mul_pos (B_pos (levels_open hy)) (Sweep.reach_pos h.valid)).le)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (mul_nonneg hc.rate (RationalResponse.factor_pos hu hu).le)).trans hC

end HighZone

end PeriodicFronts
