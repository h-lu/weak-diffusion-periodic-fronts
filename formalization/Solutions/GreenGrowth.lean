module
public import Solutions.GreenSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform weighted estimates for the smooth quantities reconstructed on a past slice
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

namespace Source
variable (hg : Source g C)
include hg

theorem prior_bound (hy : y ∈ levels) : |prior g y| ≤ 4*C*size y := by
  obtain ⟨hi,he⟩ := major_integral C hy
  have hm := setIntegral_mono_on (hg.integrable_before hy).abs hi measurableSet_Ico
    (fun x hx => hg.bound (show x ∈ levels from ⟨hx.1,hx.2.trans hy.2⟩))
  unfold prior
  rw [he] at hm
  exact abs_integral_le_integral_abs.trans (hm.trans (by linarith only [hg.pos]))

theorem after_bound (hy : y ∈ levels) :
    |after g y| ≤ 4/3*C*((1-y)*size y) := by
  obtain ⟨hi,he⟩ := size_tail hy
  unfold after
  refine abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on (hg.integrable_after hy).abs (hi.const_mul C)
      measurableSet_Ico (fun x hx => ?_)).trans_eq ?_)
  · have hm : x ∈ levels := ⟨hy.1.trans hx.1,hx.2⟩
    rw [abs_mul,abs_of_pos (sub_pos.mpr hx.2)]
    exact (mul_le_mul_of_nonneg_left (hg.bound hm) (sub_nonneg.mpr hx.2.le)).trans_eq
      (size_major hm C)
  rw [integral_const_mul,he]
  ring

theorem value_le (hy : y ∈ levels) : |value g y| ≤ (1-y)*(11*C*size y) := by
  have hp := sub_pos.mpr hy.2
  have hk := mul_le_mul_of_nonneg_left (hg.prior_bound hy) hp.le
  have hh := mul_nonneg hp.le (mul_nonneg hg.pos.le (size_pos hy).le)
  unfold value
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_pos hp]
  linarith only [hk,hg.after_bound hy,hh]

end Source

namespace Slice
variable (hs : Slice h g C)
include hs

theorem height (hy : y ∈ levels) : |h y| ≤ 11*C*size y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hy.2)
  have he : B y * h y = value g y := hs.recovers hy
  refine (mul_le_mul_of_nonneg_right (B_lower hy) (abs_nonneg (h y))).trans ?_
  rw [← abs_of_pos (B_pos (levels_open hy)),← abs_mul,he]
  exact hs.toSource.value_le hy

theorem flux_bound (hy : y ∈ levels) : |flux h y| ≤ 8*C*size y := by
  rw [hs.flux_eq hy,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hs.toSource.prior_bound hy]

theorem gradient (hy : y ∈ levels) : |B y * deriv h y| ≤ 30*C*size y := by
  have he : B y*deriv h y = flux h y + 2*y*h y := by unfold flux; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hy.1)]
  linarith only [hs.flux_bound hy,hs.height hy,
    mul_le_of_le_one_left (abs_nonneg (h y)) hy.2.le]

theorem dual_bound (hy : y ∈ levels) : (1-y)*|dual h y| ≤ C * size y :=
  (mul_le_mul_of_nonneg_left (hs.dual_le hy) (sub_nonneg.mpr hy.2.le)).trans_eq
    (size_major hy C)

theorem diffusion (hy : y ∈ levels) : |L₀ h y| ≤ 26*C*size y := by
  have he : L₀ h y = 2*(B y*h y - B y*dual h y) := by rw [dual_identity]; ring
  have hp := B_pos (levels_open hy)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hp]
  linarith only [mul_le_of_le_one_left (abs_nonneg (h y)) (B_le_one y),
    mul_le_mul_of_nonneg_right (B_upper hy) (abs_nonneg (dual h y)),
    hs.height hy,hs.dual_bound hy]

end Slice

end Green
end PeriodicFronts
