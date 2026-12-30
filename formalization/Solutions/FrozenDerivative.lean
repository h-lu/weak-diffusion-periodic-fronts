module
public import Solutions.ReadingSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import ProofInterfaces.Averaging

/-!
# Continuity of the active level and the exact derivative of the frozen shift
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {k M s : ℝ} {f : Shape}

structure Readout (d k M : ℝ) (f : Shape) : Prop where
  regular : RegularSlope f.u
  read : ∀ s ∈ band, Reading d k M f.u s (f.r s) (f.z s)

namespace Readout
variable (h : Readout d k M f)
include h

theorem radius_cont : ContinuousOn f.r band := by
  intro s hs
  have he := h.read s hs
  have hh : Tendsto (fun x => dist x s/k) (𝓝[band] s) (𝓝 0) := by
    simpa using ((continuousWithinAt_id (s := band) (x := s)).tendsto.dist
      (tendsto_const_nhds (x := s))).div_const k
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq,Real.dist_eq,le_div_iff₀ he.pos,mul_comm]
  exact he.shift_dist h.regular (h.read _ hx)

theorem level_cont : ContinuousOn f.z band := by
  intro s hs
  have he := h.read s hs
  have hh := (tendsto_iff_dist_tendsto_zero.mp (h.radius_cont s hs)).div_const k
  rw [zero_div] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq,Real.dist_eq,le_div_iff₀ he.pos,mul_comm]
  exact he.crossing_dist h.regular (h.read _ hx)

theorem secant (hs : s ∈ band) (hx : x ∈ band) (hne : x ≠ s) :
    |(f.r x-f.r s)/(x-s)-1/B (f.z s)| ≤
      |B (f.z x)-B (f.z s)|/(k*B (f.z s)) := by
  have hr := h.read s hs
  have hu := h.read x hx
  have h₁ := hr.compare h.regular hu
  have h₂ := hu.compare h.regular hr
  have hh : |(f.r x-f.r s)*B (f.z s) - (x-s)| ≤
      |B (f.z x)-B (f.z s)| * |f.r x-f.r s| := by
    rw [← abs_mul,abs_of_nonpos (by linarith only [h₁] :
      (f.r x-f.r s)*B (f.z s) - (x-s) ≤ 0)]
    exact le_trans (by linarith only [h₂]) (le_abs_self _)
  have hb := hr.pos.trans_le hr.cut
  have hp := hr.pos
  rw [div_sub_div _ _ (sub_ne_zero.mpr hne) hb.ne',mul_one,abs_div,abs_mul,
    abs_of_pos hb,div_le_div_iff₀ (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hb)
      (mul_pos hp hb)]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hp hb).le,
    mul_le_mul_of_nonneg_right (hr.shift_dist h.regular hu)
      (mul_nonneg (abs_nonneg (B (f.z x)-B (f.z s))) hb.le)]

theorem radius_deriv (hs : s ∈ band) :
    HasDerivWithinAt f.r (1/B (f.z s)) band s := by
  have hc := B_cont.continuousAt.tendsto.comp (h.level_cont s hs)
  have hl := ((tendsto_iff_dist_tendsto_zero.mp hc).div_const (k*B (f.z s))).mono_left
    (nhdsWithin_mono _ (sdiff_subset (t := {s})))
  rw [zero_div] at hl
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq,Real.dist_eq,slope_def_field]
  exact h.secant hs hx.1 hx.2

end Readout
end PeriodicFronts
