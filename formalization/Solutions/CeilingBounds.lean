module
public import Solutions.MovingRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A uniform upper bound for the radius and a lower pressure at the centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Ceiling
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ R H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ} {A : Sample d} {W : Window} {G : ℝ → Shape}

def cap (d : ℝ) := sHigh - floorS d + 2*|d|

theorem cap_pos (hl : floorS d < sLow) : 0 < cap d :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (hl.trans band_order)) (by positivity)

theorem r_cap (hf : f.Valid d) (hs : s ∈ band) : f.r s ≤ cap d := by
  have hb := (hf.2.2 s hs _ zero_level).2.1
  rw [Stationary.M_origin,B] at hb
  unfold cap
  linarith only [hb,hs.2]

variable (h : Readout d k M f)
include h

theorem center : f.u 0 ≤ 0 := by
  have hi : IntegrableOn (fun y : ℝ => 1-y) levels :=
    (continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ico_subset_Icc_self
  obtain ⟨h₀,h₁⟩ := (h.read _ low_band).centered_mass h.regular
  have he := setIntegral_mono_on (hi.mul_const (f.u 0)) h₀ measurableSet_Ico
    (fun y hy => mul_le_mul_of_nonneg_left (h.regular.inc zero_level hy hy.1)
      (sub_nonneg.mpr hy.2.le))
  rw [integral_mul_const,weight_half,h₁] at he
  linarith only [he]

theorem center_vel (hs : s ∈ band) : f.vel s 0 ≤ f.r s := by
  unfold Shape.vel
  exact add_le_of_nonpos_left (center h)

theorem r_pos (hs : s ∈ band) : 0 < f.r s :=
  (h.valid.vel_pos hs zero_level).trans_le (center_vel h hs)

theorem center_inverse (hs : s ∈ band) : 1/f.r s ≤ f.P s 0 := by
  change 1/f.r s ≤ 1/(B 0*f.vel s 0)
  rw [show B 0 = 1 by norm_num [B],one_mul]
  exact one_div_le_one_div_of_le (h.valid.vel_pos hs zero_level) (center_vel h hs)

theorem local_upper (hl : l ∈ levels) (hx : x ∈ Icc (-l) l) :
    f.u x + cap d ≤ M / B l + cap d := by
  have h₁ := abs_le.mpr hx
  have hy : |x| ∈ levels := ⟨abs_nonneg _,h₁.trans_lt hl.2⟩
  have hv := h.valid.vel_pos low_band hy
  have ha := mul_le_mul_of_nonneg_right (B_anti hy hl h₁) hv.le
  apply add_le_add_left
  rw [← Moving.slope_abs h.regular (abs_lt.mp hy.2),le_div_iff₀ (B_pos (levels_open hl)),mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (r_pos h low_band).le)
    (B_pos (levels_open hl)).le).trans (ha.trans ((h.read _ low_band).slope _ hy).2)

end Ceiling

end PeriodicFronts
