module
public import Solutions.FrozenReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The unique active level and its variation under a change of the observation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {g : ℝ → ℝ} {k M s r z S u w : ℝ}

theorem level_between (hx : x ∈ levels) (hy : y ∈ levels) : Icc x y ⊆ levels :=
  fun _ hz => ⟨hx.1.trans hz.1,hz.2.trans_lt hy.2⟩

namespace Reading
variable (h : Reading d k M g s r z) (hs : RegularSlope g)
include h hs

theorem support_strict (hy : y ∈ levels) (hne : y ≠ z) :
    shapeCost g r y-2*(1-y)*|d| < s-floorS d := by
  let f := fun x => shapeCost g r x-2*(1-x)*|d|
  have hd (x : ℝ) (hx : x ∈ levels) :
      HasDerivAt f (2*(|d|-shapePosition g r x)) x := by
    refine ((shapeCost_deriv hs.smooth.continuousOn r (levels_open hx)).fun_sub
      ((((hasDerivAt_id' x).const_sub 1).const_mul 2).mul_const |d|)).congr_deriv ?_
    ring
  rw [← h.observation]
  change f y < f z
  rcases hne.lt_or_gt with he|he
  · have hi := level_between hy h.level
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f
      (fun x => 2*(|d|-shapePosition g r x)) he
      (fun _ hv => (hd _ (hi hv)).continuousAt.continuousWithinAt)
      (fun _ hv => hd _ (hi (Ioo_subset_Icc_self hv)))
    have hh := h.position_inc hs (hi (Ioo_subset_Icc_self hx)) h.level hx.2
    rw [h.crossing] at hh
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr he)).mp
      (by rw [← hx']; exact mul_pos (by norm_num) (sub_pos.mpr hh)))
  have hi := level_between h.level hy
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f
    (fun x => 2*(|d|-shapePosition g r x)) he
    (fun _ hv => (hd _ (hi hv)).continuousAt.continuousWithinAt)
    (fun _ hv => hd _ (hi (Ioo_subset_Icc_self hv)))
  have hh := h.position_inc hs h.level (hi (Ioo_subset_Icc_self hx)) hx.1
  rw [h.crossing] at hh
  have hv := (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) (sub_neg.mpr hh))
  rw [hx',div_lt_iff₀ (sub_pos.mpr he),zero_mul] at hv
  exact sub_neg.mp hv

theorem support (hy : y ∈ levels) :
    shapeCost g r y-2*(1-y)*|d| ≤ s-floorS d := by
  rcases eq_or_ne y z with rfl|hn
  · exact h.observation.le
  exact (h.support_strict hs hy hn).le

theorem active (hy : y ∈ levels) :
    shapeCost g r y-2*(1-y)*|d| = s-floorS d ↔ y = z :=
  ⟨fun he => Classical.byContradiction fun hn => (h.support_strict hs hy hn).ne he,
    fun he => he.symm ▸ h.observation⟩

theorem compare (h' : Reading d k M g S u w) :
    B z*(u-r) ≤ S-s := by
  have he := h'.support hs h.level
  have hv := h.observation
  unfold shapeCost at he hv
  linarith only [he,hv]

theorem shift_dist (h' : Reading d k M g S u w) :
    k*|u-r| ≤ |S-s| := by
  rcases le_total r u with hr|hr
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    exact (mul_le_mul_of_nonneg_right h.cut (sub_nonneg.mpr hr)).trans
      ((h.compare hs h').trans (le_abs_self _))
  rw [abs_sub_comm u,abs_sub_comm S,abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (mul_le_mul_of_nonneg_right h'.cut (sub_nonneg.mpr hr)).trans
    ((h'.compare hs h).trans (le_abs_self _))

theorem lower_secant (hx : x ∈ levels) (hy : y ∈ levels) (hxy : x ≤ y) :
    k*(y-x) ≤ shapePosition g r y-shapePosition g r x := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hi := level_between hx hy
  exact rate_lower hlt (fun _ hu =>
    (shapePosition_deriv hs.smooth.continuousOn _ (levels_open (hi hu))).continuousAt.continuousWithinAt)
    (fun _ hu => ⟨_,shapePosition_deriv hs.smooth.continuousOn _ (levels_open
      (hi (Ioo_subset_Icc_self hu))),h.lower (hi (Ioo_subset_Icc_self hu))⟩)

theorem crossing_dist (h' : Reading d k M g S u w) :
    k*|w-z| ≤ |u-r| := by
  have he : shapePosition g r w-shapePosition g r z = (r-u)*w := by
    rw [h.crossing,← h'.crossing,shapePosition,shapePosition]
    ring
  have hh : |shapePosition g r w-shapePosition g r z| ≤ |u-r| := by
    rw [he,abs_mul,abs_sub_comm u,abs_of_nonneg h'.level.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h'.level.2.le
  rcases le_total z w with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (h.lower_secant hs h.level h'.level hl).trans ((le_abs_self _).trans hh)
  rw [abs_sub_comm] at hh
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (h.lower_secant hs h'.level h.level hl).trans ((le_abs_self _).trans hh)

theorem unique (h' : Reading d k M g s u w) : u = r ∧ w = z := by
  have he := h.shift_dist hs h'
  rw [sub_self,abs_zero] at he
  have hr := sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right he h.pos))
  have hz := h.crossing_dist hs h'
  rw [hr,sub_self,abs_zero] at hz
  exact ⟨hr,sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hz h.pos))⟩

end Reading
end PeriodicFronts
