module
public import Solutions.EndResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Averages on pressure segments crossing a threshold
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {F : ℝ → ℝ}

theorem segment_upper (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ p ∈ Icc a b, |F p| ≤ C) :
    |∫ p in a..b, F p| ≤ (b-a)*C := by
  obtain ⟨p,hp,he⟩ := TraceCost.pressure_mean hc ha (ha.trans_le hab)
  rw [uIcc_of_le hab] at hp
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_left (hu p hp) (sub_nonneg.mpr hab)

theorem segment_split (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hab : a ≤ b)
    (hl : 0 < l) (hM : 0 ≤ M) (hC : 0 ≤ C) (hs : M*l ≤ 20*b)
    (hu : ∀ p > 0, |F p| ≤ (12+M)*C) (hv : ∀ p ≥ l, |F p| ≤ 12*C) :
    |∫ p in a..b, F p| ≤ (b-a)*(32*C) := by
  have hb := ha.trans_le hab
  rcases le_or_gt l a with he|he
  · exact (segment_upper hc ha hab (fun _ hp => hv _ (he.trans hp.1))).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hC]) (sub_nonneg.mpr hab))
  rcases le_or_gt b l with hh|hh
  · have hk : M ≤ 20 := le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hh hM).trans hs) hb
    exact (segment_upper hc ha hab (fun _ hp => hu _ (ha.trans_le hp.1))).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [hk]) hC) (sub_nonneg.mpr hab))
  have hi : IntervalIntegrable F volume a l :=
    (hc.mono (show Icc a l ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc he.le
  have hj : IntervalIntegrable F volume l b :=
    (hc.mono (show Icc l b ⊆ Ioi 0 from fun _ hx => hl.trans_le hx.1)).intervalIntegrable_of_Icc hh.le
  have hg : M*(l-a) ≤ 20*(b-a) := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left hh.le (mul_nonneg hM ha.le)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply (abs_add_le _ _).trans
  linarith only [segment_upper hc ha he.le (fun _ hp => hu _ (ha.trans_le hp.1)),
    segment_upper hc hl hh.le (fun _ hp => hv _ hp.1),mul_le_mul_of_nonneg_right hg hC]

theorem oriented_split (hc : ContinuousOn F (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hM : 0 ≤ M) (hC : 0 ≤ C) (hs : M*l ≤ 20*a)
    (hu : ∀ p > 0, |F p| ≤ (12+M)*C) (hv : ∀ p ≥ l, |F p| ≤ 12*C) :
    |∫ p in a..b, F p| ≤ |b-a| *(32*C) := by
  rcases le_total a b with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact segment_split hc ha he hl hM hC (by linarith only [hs,he]) hu hv
  rw [intervalIntegral.integral_symm,abs_neg,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
  exact segment_split hc hb he hl hM hC hs hu hv

end EndGap

end PeriodicFronts
