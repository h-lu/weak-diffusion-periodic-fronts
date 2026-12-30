module
public import Solutions.ShiftTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Controlling the early growth and the late vanishing of the interpolated signal
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ShiftMode
open TrialFlow Sweep Moving Stationary TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

variable (hn : Near d) (hf : f.Valid d) (h : Law (f.z sLow) U T)
include hf h

theorem interp_height (hs : s ∈ band) :
    |interpolant f U s| ≤ height (f.z s)*T := by
  refine interp_test hf h hs (height_pos (hf.level hs)).le
    (linear_diag h.level h.positive (crossing_mem hf hs)) ?_
  rw [height]
  linarith only [sq_nonneg (1178/1000 - 216/1000*distance (f.z s)),
    Reset.distance_nonneg (hf.level hs),Reset.distance_nonneg (hf.level high_band)]

include hn

theorem obs_high :
    |obs f U sHigh| ≤ 1178/1000 * T := by
  apply obs_test hf h high_band (by norm_num)
  apply short_diag h.level h.positive (crossing_mem hf high_band)
  simpa only [Reset.Z,Cubic.level_one] using
    crossing_small hn hf (t := 1) ⟨zero_le_one,le_rfl⟩ (by norm_num)

theorem interp_early (ht : t ∈ Ioo (0:ℝ) 1) :
    |interpolant f U (Cubic.level t)| ≤ T*(1178/1000 + 216/1000*Reset.extent t) := by
  refine (interp_height hf h (Cubic.level_mem (Ioo_subset_Icc_self ht))).trans ?_
  rw [mul_comm T]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Reset.Z_distance hf hn (Ioo_subset_Ioc_self ht)) (by norm_num))) h.norm

theorem interp_late (ht : t ∈ Icc (0:ℝ) 1) (hl : 387/1000 ≤ t) :
    |interpolant f U (Cubic.level t)| ≤ T*(1/6 + 2923/1000*(1-t)) := by
  have hs := Cubic.level_mem ht
  have hd := (h.bound (crossing_mem hf high_band) (crossing_mem hf hs)
    (hf.z_anti hs high_band hs.2)).trans (mul_le_mul_of_nonneg_left
      (Reset.Z_last_distance hf hn ht hl) (sq_nonneg _))
  rw [mul_comm (T^2)] at hd
  have hi : |obs f U sHigh - obs f U (Cubic.level t)| ≤
      T*(1/6 + 1745/1000*(1-t)) := root_line ht.2 h.norm hd
  have hx := frac_mem hf hs
  have hy := mul_le_mul (sub_le_sub le_rfl (spread hf ht)) (obs_high hn hf h)
    (abs_nonneg _) (sub_nonneg.mpr ht.2)
  rw [interpolant,show obs f U (Cubic.level t) - frac f (Cubic.level t)*obs f U sHigh =
      (1-frac f (Cubic.level t))*obs f U sHigh - (obs f U sHigh - obs f U (Cubic.level t))
        by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  linarith only [hi,hy]

end ShiftMode

end PeriodicFronts
