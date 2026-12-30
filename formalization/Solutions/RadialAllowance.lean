module
public import Solutions.RadialTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Allowance for the barrier at the two observation crossings
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

def cost := ∫ x in levels, x * wall x
def allowance (k : ℝ) := 1 + (1/k)^2 + 2*cost/k
def shiftCap (k M : ℝ) := 2*(M/k)+M+1

theorem cost_nn : 0 ≤ cost :=
  setIntegral_nonneg measurableSet_Ico fun _ hx => mul_nonneg hx.1 (wall_pos hx).le

theorem allowance_one (hk : 0 < k) : 1 ≤ allowance k := by
  have hh := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) cost_nn) hk.le
  unfold allowance
  linarith only [hh,sq_nonneg (1/k)]

theorem shiftCap_large (hk : 0 < k) (hm : 0 < M) : M+1 ≤ shiftCap k M := by
  unfold shiftCap
  linarith only [div_pos hm hk]

theorem wall_at (hk : 0 < k) (hx : x ∈ levels) (hz : k ≤ B x) :
    wall x ≤ allowance k := by
  have he := distance_difference zero_level hx hx.1
  rw [distance_zero,sub_zero,sub_zero] at he
  have hu := he.trans ((div_le_div_of_nonneg_left hx.1 hk hz).trans
    (div_le_div_of_nonneg_right hx.2.le hk.le))
  have hh := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) cost_nn) hk.le
  unfold wall allowance
  linarith only [hh,pow_le_pow_left₀ (distance_nonneg hx) hu 2,hx.1]

theorem tail_at (hk : 0 < k) (hx : x ∈ levels) (hz : k ≤ B x) :
    2 * (∫ y in Ico x 1, y*wall y) ≤ B x * allowance k := by
  have hi : Ico x 1 ⊆ levels := Ico_subset_Ico_left hx.1
  have ht : (∫ y in Ico x 1, y*wall y) ≤ cost := by
    refine setIntegral_mono_set wall_weight ?_ (Eventually.of_forall (fun _ hy => hi hy))
    exact (ae_restrict_mem (show MeasurableSet levels from measurableSet_Ico)).mono
      (fun _ hy => mul_nonneg hy.1 (wall_pos hy).le)
  have he := mul_le_mul_of_nonneg_right hz (zero_le_one.trans (allowance_one hk))
  have hh : 2*cost ≤ k*allowance k := by
    rw [allowance,mul_add,mul_div_cancel₀ _ hk.ne']
    linarith only [mul_nonneg hk.le (add_nonneg zero_le_one (sq_nonneg (1/k)))]
  linarith only [he,ht,hh]

theorem offset_of_tail (hg : Readout d k M g) (hf : Readout d k M f)
    (hδ : 0 < δ) (he : ∀ y ∈ levels, radial g y - radial f y ≤ m + δ * wall y)
    (hs : s ∈ band) : 0 ≤ offset g f (m+δ*allowance k) s := by
  have hr := hg.read _ hs
  have hb := B_pos (levels_open hr.level)
  have hh := tail_compare hg hf he hr.level
  have hu := mul_le_mul_of_nonneg_left (tail_at hr.pos hr.level hr.cut) hδ.le
  apply le_of_mul_le_mul_left _ hb
  rw [mul_zero,offset]
  linarith only [hh,hu,hg.valid.active hs,(hf.valid.2.2 _ hs _ hr.level).2.1]

end Radial

end PeriodicFronts
