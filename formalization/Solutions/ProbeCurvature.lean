module
public import Solutions.ProbeSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact curvature formula and the parabolic test operator
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

variable {R S : ℝ → ℝ}

def skew (d ν : ℝ) : ST := fun _ x => tanh (ν*(x-d))

def probeTime (d ν : ℝ) (R S : ℝ → ℝ) : ST :=
  fun t x => -S t * gate (probe d ν R t x)

theorem skew_dx (d ν t x : ℝ) :
    HasDerivAt (skew d ν t) (ν * B (skew d ν t x)) x := by
  rw [mul_comm ν]
  simpa only [mul_one] using!
    (stretch_deriv (ν*(x-d))).comp x (((hasDerivAt_id' x).sub_const d).const_mul ν)

theorem probe_one (d ν : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    spatialD (probe d ν R) t x = ν * skew d ν t x * gate (probe d ν R t x) :=
  (probe_dx _ _ _ _ _).deriv

theorem probe_dxx (d ν : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (spatialD (probe d ν R) t)
      (ν^2*gate (probe d ν R t x)*(1-2*probe d ν R t x*(skew d ν t x)^2)) x := by
  rw [show spatialD (probe d ν R) t =
      fun z => ν * skew d ν t z * gate (probe d ν R t z) from funext (probe_one d ν R t)]
  refine (((skew_dx d ν t x).const_mul ν).fun_mul
    (gate_dx (probe_dx d ν R t x))).congr_deriv ?_
  unfold B skew
  ring

theorem probe_two (d ν : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    spatialD (spatialD (probe d ν R)) t x =
      ν^2*gate (probe d ν R t x)*(1-2*probe d ν R t x*(skew d ν t x)^2) :=
  (probe_dxx _ _ _ _ _).deriv

theorem probe_adjoint (hε : 0 < ε) (d ν : ℝ) (R S : ℝ → ℝ) (β : ST) (t x : ℝ) :
    Transport.adjoint ε β (probe d ν R) (probeTime d ν R S) t x ≤
      (ε*ν^2+β t x*(ν*skew d ν t x)-S t)*gate (probe d ν R t x) := by
  rw [Transport.adjoint,probeTime,probe_one,probe_two]
  have hp : 0 < probe d ν R t x := cut_pos _ _ _
  have hg : 0 ≤ gate (probe d ν R t x) := (cut_gate _ _ _).1
  linarith only [show 0 ≤ ε*ν^2*gate (probe d ν R t x) *
    (probe d ν R t x*(skew d ν t x)^2) by positivity]

end Attract

end PeriodicFronts
