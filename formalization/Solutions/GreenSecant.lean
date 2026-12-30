module
public import Solutions.GreenMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Right slopes of the potential of a possibly discontinuous source
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Green
variable {x y z a b C : ℝ} {f g h : ℝ → ℝ}

theorem interval_estimate {M : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ico a b, |f x| ≤ M) : |∫ x in Ico a b, f x| ≤ M*(b-a) := by
  have h₀ : ‖∫ x in Ico a b, f x‖ ≤ M * volume.real (Ico a b) :=
    norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
      (fun _ hx => by rw [Real.norm_eq_abs]; exact h _ hx)
  rwa [Real.norm_eq_abs,volume_real_Ico,max_eq_left (sub_nonneg.mpr hab)] at h₀

namespace Source
variable (hg : Source g C)
include hg

theorem segment_bound (ha : a ∈ levels) (hb : b ∈ levels) (hx : x ∈ Ico a b) :
    |g x| ≤ major C b := by
  have he : x ∈ levels := ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  exact (hg.bound he).trans (major_mono hg.pos he hb hx.2.le)

theorem prior_delta (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    |prior g b - prior g a| ≤ major C b * (b-a) := by
  rw [hg.prior_add ha hb hab,add_sub_cancel_left]
  exact interval_estimate hab fun _ hx => hg.segment_bound ha hb hx

theorem value_delta (ha : a ∈ levels) (hb : b ∈ levels) (hab : a ≤ b) :
    |value g b - value g a + 2*prior g a*(b-a)| ≤ 2*major C b*(b-a)^2 := by
  let r : ℝ → ℝ := fun x => (1-b)*g x - (1-x)*g x
  have hr (x : ℝ) (hx : x ∈ Ico a b) : |r x| ≤ (b-a)*major C b := by
    rw [show r x = -(b-x)*g x by unfold r; ring,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr hx.2)]
    exact mul_le_mul (sub_le_sub_left hx.1 b) (hg.segment_bound ha hb hx)
      (abs_nonneg _) (sub_nonneg.mpr hab)
  have h₁ : value g b - value g a + 2*prior g a*(b-a) = 2*∫ x in Ico a b, r x := by
    have hi := (hg.integrable_segment ha hb).const_mul (1-b)
    have hj := (hg.integrable_after ha).mono_set (Ico_subset_Ico_right hb.2.le)
    unfold value r
    rw [hg.prior_add ha hb hab,hg.after_add ha hb hab,
      integral_sub hi hj,integral_const_mul]
    ring
  rw [h₁,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (interval_estimate hab hr)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Only the right secant is used, so this also identifies the derivative
at zero. The endpoint at one is never included. -/
theorem first {v : ℝ} (he : EqOn f (value g) levels)
    (ha : a ∈ levels) (hd : HasDerivAt f v a) : v = -2*prior g a := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp
    (hd.hasDerivWithinAt (s := Ioi a))
  have hm : Tendsto (fun b => 2*major C b*(b-a)) (𝓝[>] a) (𝓝 0) := by
    have h := ((major_cont C ha).tendsto.const_mul (2:ℝ)).mul
      (tendsto_id.sub_const a)
    rw [sub_self,mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto (hs.dist (tendsto_const_nhds (x := -2*prior g a))) hm
  filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
  have hbl : b ∈ levels := ⟨ha.1.trans hb.1.le,hb.2⟩
  have hp := sub_pos.mpr hb.1
  rw [slope_def_field,Real.dist_eq,he hbl,he ha,show
      (value g b-value g a)/(b-a) - -2*prior g a =
      (value g b-value g a+2*prior g a*(b-a))/(b-a) by field_simp; ring,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (hg.value_delta ha hbl hb.1.le).trans_eq (by ring)

theorem second {v : ℝ} (he : EqOn f (fun y => -2*prior g y) levels)
    (ha : a ∈ levels) (hd : HasDerivAt f v a) : |v| ≤ 2*major C a := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp
    (hd.hasDerivWithinAt (s := Ioi a))
  apply le_of_tendsto_of_tendsto hs.abs
    (((major_cont C ha).tendsto.const_mul (2:ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT ha.2] with b hb
  have hbl : b ∈ levels := ⟨ha.1.trans hb.1.le,hb.2⟩
  have hp := sub_pos.mpr hb.1
  rw [slope_def_field,he hbl,he ha,← mul_sub,abs_div,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hp,div_le_iff₀ hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.prior_delta ha hbl hb.1.le) (by norm_num)

end Source

end Green
end PeriodicFronts
