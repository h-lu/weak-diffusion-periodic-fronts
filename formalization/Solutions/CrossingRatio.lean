module
public import Solutions.CrossingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Crossing ratios for an ordered pair of stationary shapes at arbitrary mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : Shape} {w : ℝ → ℝ} {s : ℝ}

namespace Stationary

def distance (y : ℝ) := anchored (fun x => 1/B x) y

theorem distance_rate (hy : y ∈ levels) : HasDerivAt distance (1/B y) y :=
  level_primitive_deriv B_inverse_smooth.continuousOn (levels_open hy)

theorem distance_ratio (hx : x ∈ levels) (hy : y ∈ levels)
    (hd : distance y - distance x ≤ 1/2) : B x ≤ 11/4*B y := by
  have hp := B_pos (levels_open hx)
  have hq := B_pos (levels_open hy)
  rcases le_total y x with he|he
  · linarith only [B_anti hy hx he,hq]
  let C := fun z => Real.log (B z)+2*distance z
  have hc (z : ℝ) (hz : z ∈ levels) :
      HasDerivAt C (2*(1-z)/B z) z := by
    exact (((B_deriv z).log (B_pos (levels_open hz)).ne').fun_add
      ((distance_rate hz).const_mul 2)).congr_deriv (by ring)
  have hm : StrictMonoOn C levels := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun _ hz => (hc _ hz).continuousAt.continuousWithinAt)
    intro z hz
    have hi := interior_subset hz
    rw [(hc _ hi).deriv]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hi.2)) (B_pos (levels_open hi))
  have hi := hm.monotoneOn hx hy he
  dsimp only [C] at hi
  have hl : Real.log (B x/B y) ≤ 1 := by
    rw [Real.log_div hp.ne' hq.ne']
    linarith only [hi,hd]
  apply (div_le_iff₀ hq).mp
  exact ((Real.log_le_iff_le_exp (div_pos hp hq)).mp hl).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))

end Stationary

theorem Plan.Shape.position_integral (f : Shape) (s : ℝ) (hy : y ∈ levels) :
    f.positionAt s y = ∫ x in (0:ℝ)..y, f.vel s x := by
  rw [positionAt,frozenInverse,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le hy.1]
  rfl

namespace Plan.Anchor
open Stationary
variable (h : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
include h hs hw

theorem position_bounds (hy : y ∈ levels) :
    f.mean w 0 * f.positionAt sLow y ≤ Stationary.distance y ∧
    Stationary.distance y ≤ f.mean w 0 * f.positionAt sHigh y := by
  have hi := level_between zero_level hy
  have hB := level_integral B_inverse_smooth.continuousOn (levels_open hy)
  have hv (s : ℝ) : IntervalIntegrable (f.vel s) volume 0 y :=
    ((h.valid.vel_cont s).mono hi).intervalIntegrable_of_Icc hy.1
  rw [Shape.position_integral f sLow hy,Shape.position_integral f sHigh hy,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hy.1 ((hv _).const_mul _) hB
    (fun _ hx => h.below hs hw (hi hx)),
    intervalIntegral.integral_mono_on hy.1 hB ((hv _).const_mul _)
      (fun _ hx => h.above hs hw (hi hx))⟩

theorem end_distance (hd : 0 ≤ d) :
    f.mean w 0 * |d| ≤ Stationary.distance (f.z sHigh) + 3/10 := by
  have hz := h.valid.level high_band
  have he := h.valid.crossing high_band
  rw [h.valid.position_change sLow sHigh hz] at he
  have hu := h.shift_scale hs hw hd low_band (a := 1) zero_le_one (by simp)
  have hv : (f.r sHigh-f.r sLow)*f.z sHigh ≤ (f.r sHigh-f.r sLow)*f.z sLow :=
    mul_le_mul_of_nonneg_left (h.valid.z_anti low_band high_band band_order.le)
      (sub_nonneg.mpr (h.valid.r_strict low_band high_band band_order).le)
  rw [← he,mul_add]
  exact add_le_add (h.position_bounds hs hw hz).1 ((mul_le_mul_of_nonneg_left hv
    (h.c_pos hw).le).trans (by simpa only [mul_one] using hu))

theorem late_distance (hd : 0 ≤ d) (hb : s ∈ Icc early sHigh) :
    Stationary.distance (f.z s) ≤ f.mean w 0 * |d| + 1/5 := by
  have hm : s ∈ band := ⟨early_mem.1.le.trans hb.1,hb.2⟩
  have hz := h.valid.level hm
  have he := (h.position_bounds hs hw hz).2
  rw [h.valid.position_change s sHigh hz,h.valid.crossing hm,mul_add] at he
  have ha := hb.1
  unfold early at ha
  have ht := h.shift_scale hs hw hd hm (a := 2/3) (by norm_num) (by linarith only [ha])
  linarith only [he,ht]

theorem high_cross_ratio (hg : Anchor d w g) (hc : g.mean w 0 ≤ f.mean w 0)
    (hb : s ∈ Icc early sHigh) : B (f.z sHigh) ≤ 11/4*B (g.z s) := by
  rcases lt_or_ge d 0 with hd|hd
  · linarith only [B_le_one (f.z sHigh),hg.valid.negative_mass_crossing hs hd hb]
  apply distance_ratio (h.valid.level high_band) (hg.valid.level
    (show s ∈ band from ⟨early_mem.1.le.trans hb.1,hb.2⟩))
  linarith only [h.end_distance hs hw hd,hg.late_distance hs hw hd hb,
    mul_le_mul_of_nonneg_right hc (abs_nonneg d)]

end Plan.Anchor
end PeriodicFronts
