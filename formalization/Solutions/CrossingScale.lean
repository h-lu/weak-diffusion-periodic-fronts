module
public import Solutions.HarmonicBounds
public import Solutions.SpeedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scaling estimates at the actual crossing for both signs of the mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {f g : Shape} {w : ℝ → ℝ} {s : ℝ}

theorem Plan.Shape.Valid.vel_integrable (h : f.Valid d) (s : ℝ) :
    IntegrableOn (fun y => (1-y)*f.vel s y) levels := by
  have hi : IntegrableOn (fun y : ℝ => (1-y)*f.r s) levels :=
    (((continuous_const.sub continuous_id').mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Ico_subset_Icc_self
  exact (h.1.2.2.1.add hi).congr_fun (by intro y _; simp only [Shape.vel,Pi.add_apply,mul_add])
    measurableSet_Ico

namespace Plan.Anchor
variable (h : Anchor d w f) (hs : floorS d < sLow) (hw : Speed w)
include h hs hw

theorem exterior_harmonic :
    f.mean w 0 * (sLow-floorS d) * (1+f.z sLow) ≤ 2*(1-f.z sLow) := by
  let Z := f.z sLow
  let c := f.mean w 0
  have hz : Z ∈ levels := h.valid.level low_band
  have hi : Ico Z 1 ⊆ levels := Ico_subset_Ico_left hz.1
  have hc : 0 < c := h.c_pos hw
  have hj := (((h.valid.vel_integrable sLow).mono_set hi).const_mul c).mul_const (1+Z)
  have he := setIntegral_mono_on hj
    (integrableOn_const (C := (1:ℝ)) measure_Ico_lt_top.ne) measurableSet_Ico
    (fun y hy => by
      have hy' := hi hy
      calc
        c*((1-y)*f.vel sLow y)*(1+Z) ≤ c*((1-y)*f.vel sLow y)*(1+y) :=
          mul_le_mul_of_nonneg_left (by linarith only [hy.1]) (mul_nonneg hc.le
            (mul_nonneg (sub_nonneg.mpr hy'.2.le) (h.valid.vel_pos low_band hy').le))
        _ = c * B y * f.vel sLow y := by unfold B; ring
        _ ≤ 1 := (h.harmonic hs hw hy').1.le)
  rw [integral_mul_const,integral_const_mul,setIntegral_const,volume_real_Ico,
    smul_eq_mul,max_eq_left (sub_nonneg.mpr hz.2.le),mul_one] at he
  rw [h.valid.outside_eq low_band]
  dsimp only [c,Z] at he
  linarith only [he]

theorem scale_at_low (hd : 0 ≤ d) :
    10 * f.mean w 0 * f.z sLow * (sHigh-sLow) ≤ 3 * B (f.z sLow) := by
  let Z := f.z sLow
  have hz : Z ∈ levels := h.valid.level low_band
  have hp : 0 < 1+Z := by linarith only [hz.1]
  have he := h.exterior_harmonic hs hw
  rw [threshold_cases.2.2 _ hd,sub_zero] at he
  have hi := mul_le_mul_of_nonneg_left Stationary.band_sizes.1
    (mul_nonneg (h.c_pos hw).le (mul_nonneg hz.1 hp.le))
  have hj := mul_le_mul_of_nonneg_left he hz.1
  have hk := mul_nonneg (sub_nonneg.mpr hz.2.le) (sq_nonneg (1-Z))
  apply le_of_mul_le_mul_right _ hp
  unfold B
  dsimp only [Z] at *
  linarith only [hi,hj,hk]

theorem shift_scale (hd : 0 ≤ d) (hb : s ∈ band) {a : ℝ} (ha : 0 ≤ a)
    (ht : sHigh-s ≤ a*(sHigh-sLow)) :
    f.mean w 0 * ((f.r sHigh-f.r s)*f.z s) ≤ 3/10*a := by
  let Z := f.z sLow
  have hz := h.valid.level hb
  have hc := h.c_pos hw
  have hh := h.valid.shift_bounds hb high_band
  have hZ := h.valid.z_anti low_band hb hb.1
  have hB := B_pos (levels_open (h.valid.level low_band))
  have he : B Z * (f.r sHigh-f.r s) ≤ a*(sHigh-sLow) :=
    (mul_le_mul_of_nonneg_right (B_anti hz (h.valid.level low_band) hZ)
      (sub_nonneg.mpr (h.valid.r_strict.monotoneOn hb high_band hb.2))).trans (hh.1.trans ht)
  have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hz.1)
  have h₂ := mul_le_mul_of_nonneg_left hZ
    (mul_nonneg hc.le (mul_nonneg ha (sub_nonneg.mpr band_order.le)))
  have h₃ := mul_le_mul_of_nonneg_right (h.scale_at_low hs hw hd) ha
  apply le_of_mul_le_mul_right _ hB
  dsimp only [Z] at h₁
  linarith only [h₁,h₂,h₃]

end Plan.Anchor

theorem Plan.Shape.Valid.negative_mass_crossing (h : f.Valid d) (hs : floorS d < sLow)
    (hd : d < 0) (hb : s ∈ Icc Stationary.early sHigh) : 1 ≤ 2*B (f.z s) := by
  have hm : s ∈ band := ⟨Stationary.early_mem.1.le.trans hb.1,hb.2⟩
  have hz := h.level hm
  have hh := h.crossing_bound hm
  rw [floorS,max_eq_left (neg_nonneg.mpr hd.le)] at hs
  rw [abs_of_neg hd] at hh
  have ht := hb.1
  unfold Stationary.early at ht
  have hp := B_pos (levels_open hz)
  have ha : 0 < s-sLow := sub_pos.mpr (Stationary.early_mem.1.trans_le hb.1)
  have hu : -d ≤ 27/20 * (s-sLow) := by linarith only [hs,ht,Stationary.band_sizes.2.1]
  have he : f.z s ≤ 27/20 * B (f.z s) := by
    apply le_of_mul_le_mul_left _ ha
    exact hh.trans ((mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring))
  unfold B at he ⊢
  by_contra! he'
  have hq : f.z s ≤ 27/40 := by linarith only [he,he']
  nlinarith only [he',pow_le_pow_left₀ hz.1 hq 2]

end PeriodicFronts
