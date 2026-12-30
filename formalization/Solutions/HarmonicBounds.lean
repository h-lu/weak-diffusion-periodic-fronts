module
public import Solutions.ShapeClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint harmonic bounds for every stationary limit of the PDE
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : Shape} {w : ℝ → ℝ} {s : ℝ}

theorem band_lt {F G : ℝ → ℝ} (hF : ContinuousOn F band) (hG : ContinuousOn G band)
    (hl : ∀ s ∈ band, F s ≤ G s) (hh : ∃ s ∈ band, F s < G s) :
    (∫ s in band, F s) < ∫ s in band, G s := by
  rw [band,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le band_order.le,← intervalIntegral.integral_of_le band_order.le]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt band_order
    hF hG (fun _ hs => hl _ (Ioc_subset_Icc_self hs)) hh

namespace Plan.Shape.Valid
variable (h : f.Valid d)
include h

theorem press_strict (hy : y ∈ levels) :
    StrictAntiOn (fun s => f.P s y) band := by
  intro a ha b hb hab
  exact one_div_lt_one_div_of_lt ((h.frozen_at ha).1 y hy)
    (mul_lt_mul_of_pos_left (show f.u y + f.r a < f.u y + f.r b by linarith only [h.r_strict ha hb hab]) (B_pos (levels_open hy)))

theorem mean_inside (hw : Speed w) (hy : y ∈ levels) :
    f.P sHigh y < f.mean w y ∧ f.mean w y < f.P sLow y := by
  have hq := h.press_strict hy
  have hp (s : ℝ) (hs : s ∈ band) := mul_pos (hw.2.2.1 _ hs) (h.j_pos hs)
  have ht := h.travel_pos hw
  constructor
  · apply lt_of_mul_lt_mul_left _ ht.le
    rw [h.mean_mul hw,Shape.travel,← integral_mul_const]
    refine band_lt ((h.travel_cont hw).mul continuousOn_const) (h.mean_cont hw hy)
      (fun s hs => mul_le_mul_of_nonneg_left (hq.antitoneOn hs high_band hs.2)
        (hp _ hs).le) ⟨sLow,low_band,?_⟩
    exact mul_lt_mul_of_pos_left (hq low_band high_band band_order) (hp _ low_band)
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [h.mean_mul hw,Shape.travel,← integral_mul_const]
  refine band_lt (h.mean_cont hw hy) ((h.travel_cont hw).mul continuousOn_const)
    (fun s hs => mul_le_mul_of_nonneg_left (hq.antitoneOn low_band hs hs.1)
      (hp _ hs).le) ⟨sHigh,high_band,?_⟩
  exact mul_lt_mul_of_pos_left (hq low_band high_band band_order) (hp _ high_band)

end Plan.Shape.Valid

namespace Plan.Anchor
variable (h : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
include h hw

theorem c_pos : 0 < f.mean w 0 := h.valid.mean_pos hw zero_level

include hs

theorem harmonic (hy : y ∈ levels) :
    f.mean w 0 * B y * f.vel sLow y < 1 ∧ 1 < f.mean w 0 * B y * f.vel sHigh y := by
  have he := h.valid.mean_inside hw hy
  rw [h.constant hs hw hy,Shape.P,Shape.P] at he
  rw [mul_assoc,mul_assoc]
  exact ⟨(lt_div_iff₀ ((h.valid.frozen_at low_band).1 _ hy)).mp he.2,
    (div_lt_iff₀ ((h.valid.frozen_at high_band).1 _ hy)).mp he.1⟩

theorem below (hy : y ∈ levels) :
    f.mean w 0 * f.vel sLow y ≤ 1/B y := by
  rw [le_div_iff₀ (B_pos (levels_open hy)),mul_right_comm]
  exact (h.harmonic hs hw hy).1.le

theorem above (hy : y ∈ levels) :
    1/B y ≤ f.mean w 0 * f.vel sHigh y := by
  rw [div_le_iff₀ (B_pos (levels_open hy)),mul_right_comm]
  exact (h.harmonic hs hw hy).2.le

theorem ordered {g : Shape} (hg : Anchor d w g) (hc : g.mean w 0 ≤ f.mean w 0)
    (hy : y ∈ levels) : f.u y - g.u y ≤ g.r sHigh - f.r sLow := by
  have he := (mul_le_mul_of_nonneg_right hc (h.valid.vel_pos low_band hy).le).trans
    ((h.below hs hw hy).trans (hg.above hs hw hy))
  have hv := le_of_mul_le_mul_left he (hg.c_pos hw)
  unfold Shape.vel at hv
  linarith only [hv]

end Plan.Anchor
end PeriodicFronts
