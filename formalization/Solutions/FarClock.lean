module
public import Solutions.FarStretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Duration relative to the minimum speed and the displacement range
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

theorem at_level (hs : s ∈ band) : ∃ t ∈ Icc (0:ℝ) 1, level t = s := by
  have he : level ((s-sLow)/Cubic.width) = s := by
    unfold level
    rw [div_mul_cancel₀ _ Cubic.width_pos.ne']
    ring
  exact ⟨_,⟨level_inc.le_iff_le.mp (by rw [he,level_zero]; exact hs.1),
    level_inc.le_iff_le.mp (by rw [he,level_one]; exact hs.2)⟩,he⟩

theorem speed_min (hc : Cut w c) (hs : s ∈ band) : W w c ≤ w s := by
  obtain ⟨t,ht,rfl⟩ := at_level hs
  exact hc.minimum ht

theorem band_primitive {F G : ℝ → ℝ} (hc : ContinuousOn F band) (hi : ContinuousOn G band)
    (hd : ∀ s ∈ Ioo sLow sHigh, HasDerivAt F (G s) s) :
    (∫ s in band, G s) = F sHigh - F sLow := by
  rw [band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le band_order.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le band_order.le hc hd
    (hi.intervalIntegrable_of_Icc band_order.le)

theorem jac_total (hf : f.Valid d) : (∫ s in band, f.j s) = span f :=
  band_primitive hf.r_cont hf.j_cont (fun _ hs => hf.shift_rate hs)

theorem excess (hc : Cut w c) :
    (∫ t in (0:ℝ)..1, (W w t-W w c)) ≤ 299/10000 := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (W_int hc.speed le_rfl hc.mem.2 hc.mem.1) (W_int hc.speed hc.mem.1 le_rfl hc.mem.2)
  have h₁ := hc.moment_minus
  have h₂ := hc.moment_plus
  rw [hc.moment_minus_eq] at h₁
  rw [hc.moment_plus_eq] at h₂
  rw [intervalIntegral.integral_sub (W_int hc.speed le_rfl le_rfl zero_le_one)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
  linarith only [he,h₁,h₂]

theorem duration (hf : f.Valid d) (hc : Cut w c) :
    f.travel w - W w c * span f ≤ length f * (299/10000) := by
  have hi : IntegrableOn f.j band := hf.j_cont.integrableOn_compact isCompact_Icc
  rw [Shape.travel,← jac_total hf,← integral_const_mul,
    ← integral_sub (hf.travel_integrable hc.speed) (hi.const_mul _),Reset.normalize]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (excess hc) (length_pos hf).le)
  rw [← intervalIntegral.integral_const_mul]
  have hl := Reset.compose_level
    ((hf.travel_cont hc.speed).sub (continuousOn_const (c := W w c) |>.mul hf.j_cont))
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_const.mul hl).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_const.mul ((W_cont hc.speed).sub continuousOn_const)).intervalIntegrable_of_Icc
      zero_le_one) ?_
  intro t ht
  have hd : Cubic.width * f.j (level t) ≤ length f := by
    have hh := hf.j_anti low_band (level_mem ht) (level_mem ht).1
    exact (mul_le_mul_of_nonneg_left hh Cubic.width_pos.le).trans_eq
      (by rw [Shape.j,length,← div_eq_mul_one_div])
  have hu := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (hc.minimum ht))
  change Cubic.width*(W w t * f.j (level t) - W w c * f.j (level t)) ≤ _
  linarith only [hu]

theorem Base.duration_bound (h : Base d w f) (hc : Cut w c) :
    f.travel w ≤ 111/100 * W w c * span f := by
  linarith only [duration h.valid hc,h.stretch,
    mul_le_mul_of_nonneg_right hc.positive.le (span_pos h.valid).le,span_pos h.valid]

end Radial

end PeriodicFronts
