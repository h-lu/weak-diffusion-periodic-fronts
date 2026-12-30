module
public import Solutions.EdgeQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparing the actual rim to a width-independent weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open Radial TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def amplitude (d x : ℝ) := √((1-x)/capLength d)

def transport (d x : ℝ) := (1-x)*amplitude d x

def potential (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  transport d x * dev f w x ^ 2 / 2

def current (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  transport d x * dev f w x * deriv (press f w) x - 3/4 * amplitude d x * dev f w x ^ 2

theorem amplitude_cont (d : ℝ) : Continuous (amplitude d) :=
  ((continuous_const.sub continuous_id').div_const _).sqrt

theorem transport_cont (d : ℝ) : Continuous (transport d) :=
  (continuous_const.sub continuous_id').mul (amplitude_cont d)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn

theorem amplitude_pos (hx : x < 1) : 0 < amplitude d x :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hx) (cap_spec hn).1.1)

theorem amplitude_sq (hx : x < 1) : capLength d * amplitude d x ^ 2 = 1-x := by
  have hc := (cap_spec hn).1.1
  rw [amplitude,Real.sq_sqrt (div_pos (sub_pos.mpr hx) hc).le,mul_div_cancel₀ _ hc.ne']

include hf hw

theorem rim_interval (hx : x ∈ Ico (f.z sLow) 1) :
    rim d f w x ∈ Icc (amplitude d x ^ 2) 1 := by
  refine ⟨?_,(rim_mem hn hf hw (outer_mem hf hx)).2⟩
  rw [amplitude,Real.sq_sqrt (div_pos (sub_pos.mpr hx.2) (cap_spec hn).1.1).le]
  exact rim_lower hn hf hw hx

theorem current_le (hx : x ∈ Ico (f.z sLow) 1) :
    current d f w x ≤ edgeTerm (TrialFlow.trial d f w) x +
      2/75*capLength d * (TrialFlow.trial d f w).outside x := by
  have hc := (cap_spec hn).1
  have h := transport_bound hc.1 hc.2.le (sub_pos.mpr hx.2) (amplitude_pos hn hx.2)
    (amplitude_sq hn hx.2) (rim_interval hn hf hw hx) (dev f w x) (deriv (press f w) x)
  rw [show (1-x)*(2-(1-x)) = B x by unfold B; ring] at h
  exact h

end EdgeGain

end PeriodicFronts
