module
public import Solutions.CubicArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive and negative variations without differentiability at the turning point
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
namespace Cubic
open Stationary
variable {x y t s a b c : ℝ} {m p w : ℝ → ℝ}

theorem on_segment {f : ℝ → ℝ} (hi : IntegrableOn f (Icc (0:ℝ) 1))
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hi.mono_set (Icc_subset_Icc ha hb))

theorem deriv_W (hw : Speed w) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (W w) (deriv (W w) t) t :=
  (W_deriv hw ht).differentiableAt.hasDerivAt

theorem W_int (hw : Speed w) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (W w) volume a b :=
  ((W_cont hw).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

namespace Cut
variable (h : Cut w c)
include h

theorem minus_before (ht : t ∈ Ioo 0 c) : nMinus w t = -deriv (W w) t :=
  max_eq_left (neg_nonneg.mpr (h.down t ht))

theorem minus_after (ht : t ∈ Ioo c 1) : nMinus w t = 0 :=
  max_eq_right (neg_nonpos.mpr (h.up t ht))

theorem plus_before (ht : t ∈ Ioo 0 c) : nPlus w t = 0 :=
  max_eq_right (h.down t ht)

theorem plus_after (ht : t ∈ Ioo c 1) : nPlus w t = deriv (W w) t :=
  max_eq_left (h.up t ht)

theorem deriv_integral (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ t in a..b, deriv (W w) t) = W w b - W w a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((W_cont h.speed).mono (Icc_subset_Icc ha hb))
    (fun _ ht => deriv_W h.speed (Ioo_subset_Ioo ha hb ht))
    (on_segment h.deriv_int ha hb hab)

theorem minus_segment (ha : 0 ≤ a) (hb : b ≤ c) (hab : a ≤ b) :
    (∫ t in a..b, nMinus w t) = W w a - W w b := by
  have he : (∫ t in a..b, nMinus w t) = ∫ t in a..b, -deriv (W w) t :=
    intervalIntegral.integral_congr_Ioo_of_le hab
      (fun _ ht => h.minus_before (Ioo_subset_Ioo ha hb ht))
  rw [he,intervalIntegral.integral_neg,h.deriv_integral ha (hb.trans h.mem.2) hab,neg_sub]

theorem plus_segment (ha : c ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ t in a..b, nPlus w t) = W w b - W w a := by
  rw [← h.deriv_integral (h.mem.1.trans ha) hb hab]
  exact intervalIntegral.integral_congr_Ioo_of_le hab
    (fun _ ht => h.plus_after (Ioo_subset_Ioo ha hb ht))

theorem minus_tail (ha : c ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t * nMinus w t) = 0 := by
  have he : (∫ t in a..b, f t * nMinus w t) = ∫ _ in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    simp only [h.minus_after (Ioo_subset_Ioo ha hb ht),mul_zero]
  simpa only [intervalIntegral.integral_zero] using he

theorem plus_head (ha : 0 ≤ a) (hb : b ≤ c) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t * nPlus w t) = 0 := by
  have he : (∫ t in a..b, f t * nPlus w t) = ∫ _ in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    simp only [h.plus_before (Ioo_subset_Ioo ha hb ht),mul_zero]
  simpa only [intervalIntegral.integral_zero] using he

theorem cum_minus (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..t, nMinus w u) = W w 0 - W w (min t c) := by
  rcases le_total t c with ha|ha
  · rw [min_eq_left ha,h.minus_segment le_rfl ha ht.1]
  have hi := minus_int h.speed
  have hz := h.minus_tail le_rfl ht.2 ha (fun _ => 1)
  simp only [one_mul] at hz
  rw [min_eq_right ha,← intervalIntegral.integral_add_adjacent_intervals
    (on_segment hi le_rfl h.mem.2 h.mem.1) (on_segment hi h.mem.1 ht.2 ha),
    h.minus_segment le_rfl le_rfl h.mem.1,hz,add_zero]

theorem mass_minus : (∫ t in (0:ℝ)..1, nMinus w t) = W w 0 - W w c := by
  rw [h.cum_minus ⟨zero_le_one,le_rfl⟩,min_eq_right h.mem.2]

theorem mass_plus : (∫ t in (0:ℝ)..1, nPlus w t) = W w 1 - W w c := by
  have hi := plus_int h.speed
  have hz := h.plus_head le_rfl le_rfl h.mem.1 (fun _ => 1)
  simp only [one_mul] at hz
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (on_segment hi le_rfl h.mem.2 h.mem.1) (on_segment hi h.mem.1 le_rfl h.mem.2),
    h.plus_segment le_rfl le_rfl h.mem.2,hz,zero_add]

theorem ibp {g G : ℝ → ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hG : IntervalIntegrable G volume a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (G t) t) :
    (∫ t in a..b, g t * deriv (W w) t) =
      g b * W w b - g a * W w a - ∫ t in a..b, G t * W w t := by
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
  · rwa [uIcc_of_le hab]
  · rw [uIcc_of_le hab]
    exact (W_cont h.speed).mono (Icc_subset_Icc ha hb)
  · rwa [min_eq_left hab,max_eq_right hab]
  · rw [min_eq_left hab,max_eq_right hab]
    exact fun _ ht => deriv_W h.speed (Ioo_subset_Ioo ha hb ht)
  · exact hG
  exact on_segment h.deriv_int ha hb hab

end Cut

theorem plus_zero (hw : Speed w) (ht : t ∈ Ioo (0:ℝ) (387/1000)) : nPlus w t = 0 := by
  obtain ⟨c,h⟩ := exists_cut hw
  exact h.plus_before ⟨ht.1,ht.2.trans_le h.loc.1⟩

theorem mass_bounds (hw : Speed w) :
    (∫ t in (0:ℝ)..1, nMinus w t) ≤ 105/1000 ∧
    (∫ t in (0:ℝ)..1, nPlus w t) ≤ 239/1000 := by
  obtain ⟨c,h⟩ := exists_cut hw
  rw [h.mass_minus,h.mass_plus]
  constructor <;> linarith only [h.positive,(W_ends hw).1.2,(W_ends hw).2.2]

end Cubic
end PeriodicFronts
