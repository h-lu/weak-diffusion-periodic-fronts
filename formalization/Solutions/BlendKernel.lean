module
public import Solutions.LiftAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact heat action for all positive dilations
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false

namespace FieldCone

variable {ε T s : ℝ}

theorem heat_dilate (hε : 0 < ε) (hT : 0 < T) (hs : 0 < s) (y : ℝ) :
    kernel ε T y = √s * kernel ε (T*s) (√s*y) := by
  rw [kernel,kernel,mul_pow,sq_sqrt hs.le,
    show -(s*y^2)/(4*ε*(T*s)) = -(y^2)/(4*ε*T) by field_simp,
    ← mul_assoc (4*π*ε),sqrt_mul (by positivity : 0 ≤ 4*π*ε*T)]
  field_simp

theorem heatX_dilate (hε : 0 < ε) (hT : 0 < T) (hs : 0 < s) (y : ℝ) :
    kernelX ε T y = √s * (√s * kernelX ε (T*s) (√s*y)) := by
  rw [kernelX,kernelX,heat_dilate hε hT hs,← mul_assoc (√s),mul_self_sqrt hs.le]
  field_simp

private theorem change_space (hs : 0 < s) (u : L1) (k : ℝ → ℝ) :
    (∫ y, (√s * k (√s*y)) • shiftLp u (√s*y)) = smear k u := by
  have hh := sqrt_pos.mpr hs
  have he := Measure.integral_comp_mul_left (fun y => k y • shiftLp u y) (√s)
  rw [abs_of_pos (inv_pos.mpr hh)] at he
  simp_rw [mul_smul,integral_smul,he, smul_inv_smul₀ hh.ne']
  rfl

theorem blend_heat_spatial (hε : 0 < ε) (hT : 0 < T) (hs : 0 < s) (z : LiftSpace) :
    spatial (blend s (heatL ε T) z) = convL (heatL ε (T*s)) (spatial z) := by
  rw [blend_spatial,← smear_eq_convL (heatL_ae hε (mul_pos hT hs)),← change_space hs]
  apply integral_congr_ae
  filter_upwards [heatL_ae hε hT] with y hy
  rw [hy,heat_dilate hε hT hs]

theorem blend_heatX_spatial (hε : 0 < ε) (hT : 0 < T) (hs : 0 < s) (z : LiftSpace) :
    spatial (blend s (heatXL ε T) z) = √s • convL (heatXL ε (T*s)) (spatial z) := by
  rw [blend_spatial,← smear_eq_convL (heatXL_ae hε (mul_pos hT hs)),← change_space hs,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards [heatXL_ae hε hT] with y hy
  rw [hy,heatX_dilate hε hT hs,mul_smul]

theorem blend_heat_scalar (hε : 0 < ε) (hT : 0 < T) (s : ℝ) (z : LiftSpace) :
    scalar (blend s (heatL ε T) z) = scalar z := by
  rw [blend_scalar,integral_congr_ae (heatL_ae hε hT),heat_mass hε hT,one_mul]

theorem blend_heatX_scalar (hε : 0 < ε) (hT : 0 < T) (s : ℝ) (z : LiftSpace) :
    scalar (blend s (heatXL ε T) z) = 0 := by
  rw [blend_scalar,integral_congr_ae (heatXL_ae hε hT),heatX_mass hε hT,zero_mul]

theorem blend_heat_zero (hε : 0 < ε) (hT : 0 < T) (z : LiftSpace) :
    blend 0 (heatL ε T) z = z := by
  simp only [blend_eq,sqrt_zero,zero_mul,slide_zero,integral_smul_const,
    integral_congr_ae (heatL_ae hε hT),heat_mass hε hT,one_smul]

theorem blend_heat_trace (hε : 0 < ε) (hT : 0 < T) (hs : 0 ≤ s)
    {z : LiftSpace} (hz : z ∈ matched) :
    blend s (heatL ε T) z = blend (T*s) (heatL ε 1) z := by
  rcases hs.eq_or_lt with he|he
  · rw [← he,mul_zero,blend_heat_zero hε hT,blend_heat_zero hε one_pos]
  refine matched_ext (blend_matched _ _ hz) (blend_matched _ _ hz) ?_ ?_
  · rw [blend_heat_spatial hε hT he,blend_heat_spatial hε one_pos (mul_pos hT he),one_mul]
  rw [blend_heat_scalar hε hT,blend_heat_scalar hε one_pos]

end FieldCone
end PeriodicFronts
