module
public import Solutions.ShiftShare
public import Solutions.TraceLawGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two complementary bounds for interpolation along the displacement fraction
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

def interpolant (f : Shape) (U : ℝ → ℝ) (s : ℝ) :=
  obs f U s - frac f s * obs f U sHigh

theorem rest_interpolant (hf : f.Valid d) (w : ℝ → ℝ) (hs : s ∈ band) :
    rest f w s = interpolant f (TraceCost.field f w) s := by
  rw [rest,high,interpolant,obs,obs,field_signal hf _ hs,field_signal hf _ high_band,frac]
  ring

variable (hf : f.Valid d) (h : Law (f.z sLow) U T)
include hf h

theorem interp_cont : ContinuousOn (interpolant f U) band :=
  (h.obs_cont hf).sub ((frac_cont hf).mul continuousOn_const)

theorem obs_test (hs : s ∈ band) (hc : 0 ≤ C) (hd : diag (f.z sLow) (f.z s) ≤ C^2) :
    |obs f U s| ≤ C*T := by
  have hi := h.test _ (crossing_mem hf hs) _ (crossing_mem hf hs) 1 0
  simp only [one_mul,one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at hi
  refine le_of_sq_le_sq ?_ (mul_nonneg hc h.norm)
  rw [sq_abs,mul_pow,mul_comm]
  exact hi.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

theorem interp_test (hs : s ∈ band) (hc : 0 ≤ C) (hd : diag (f.z sLow) (f.z s) ≤ C^2)
    (he : distance (f.z s) - distance (f.z sHigh) ≤ C^2) :
    |interpolant f U s| ≤ C*T := by
  have hi := h.bound (crossing_mem hf high_band) (crossing_mem hf hs)
    (hf.z_anti hs high_band hs.2)
  have hu : |obs f U s - obs f U sHigh| ≤ C*T := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hc h.norm)
    rw [sq_abs,sub_sq_comm,mul_pow,mul_comm]
    exact hi.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hx := frac_mem hf hs
  rw [interpolant,show obs f U s - frac f s * obs f U sHigh =
    (1-frac f s)*obs f U s + frac f s*(obs f U s - obs f U sHigh) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  linarith only [mul_le_mul_of_nonneg_left (obs_test hf h hs hc hd) (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hu hx.1]

theorem interp_short (hs : s ∈ band) :
    |interpolant f U s| ≤ √(TraceCost.span f)*T := by
  apply interp_test hf h hs (sqrt_nonneg _)
  · rw [sq_sqrt (span_nonneg hf)]
    exact (diag_near_end h.level h.positive (crossing_mem hf hs)).trans
      (sub_le_sub le_rfl (Reset.distance_inc.monotoneOn (hf.level high_band)
        (hf.level hs) (hf.z_anti hs high_band hs.2)))
  rw [sq_sqrt (span_nonneg hf)]
  exact sub_le_sub (Reset.distance_inc.monotoneOn (hf.level hs) (hf.level low_band)
    (hf.z_anti low_band hs hs.1)) le_rfl

end ShiftMode

end PeriodicFronts
