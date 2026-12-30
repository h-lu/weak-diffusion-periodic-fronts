module
public import Solutions.ScaledTailIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The normalized exterior upper bound and cap identity
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def saving (s ρ : ℝ) :=
  radial (19/40*s) (-(441/5000)*s^2) (67/10000*s^3) (-(9/50000)*s^4) ρ

theorem normalized (hρ : 0 < ρ) (s : ℝ) :
    MassDistance.tailAbove (s/ρ) ρ = MassDistance.base ρ - ρ*saving s ρ := by
  unfold MassDistance.tailAbove MassDistance.tail saving
  rw [← weighted_scale hρ]
  simp only [div_pow,← mul_div_assoc]

theorem volume (hρ : 0 < ρ) (h : ρ ≤ r) (hr : r ≤ 1) (s : ℝ) :
    MassDistance.outerHi (s/ρ) ρ ≤
      ρ*(MassDistance.base r/r-saving s ρ) := by
  refine (min_le_left _ _).trans ?_
  rw [normalized hρ]
  have hi := mul_le_mul_of_nonneg_left (log_slope hρ h hr) hρ.le
  rw [mul_div_cancel₀ _ hρ.ne'] at hi
  linarith only [hi]

theorem cap_identity (hn : Near d) (q : ℝ) :
    q/capLength d * gap d =
      capLength d * (q*Observation.ratio/(2-capLength d)^2) := by
  have hy := (cap_spec hn).1
  have hd : 0 < 2-capLength d := by linarith only [hy.2]
  have hp := hy.1
  field_simp
  linarith only [congrArg (q*·) (Observation.gap_ratio hn)]

end ScaledTail

end PeriodicFronts
