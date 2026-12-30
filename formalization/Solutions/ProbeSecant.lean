module
public import Solutions.ProbeDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Applying the bounded test to the physical nonlinear difference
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

open Transport
variable {n m₀ : ST} {E A R : ℝ → ℝ}

def diff (n m : ST) : ST := fun t x => n t x - m t x

def drift (E : ℝ → ℝ) (n m : ST) : ST :=
  fun t x => velocity (E t) (n t x) (m t x)

def forcing (E A : ℝ → ℝ) (m : ST) : ST :=
  fun t x => input (E t) (A t) (m t x) (spatialD m t x)

def speed (ε ν : ℝ) (A : ℝ → ℝ) := fun t => slopeSpeed ε ν (A t)
def driftCost (ν M K : ℝ) := 2*ν*M*(2+2*K)

structure Data (d ε ν M K t : ℝ) (E A : ℝ → ℝ) (n m : ST) : Prop where
  field : |F (A t)| ≤ M
  perturbed : ∀ x, n t x ∈ Icc (0:ℝ) 1
  profile : ∀ x, m t x ∈ Icc (0:ℝ) 1
  small : ∀ x, 7*|E t-A t| + M*|n t x-m t x| ≤ ε*ν/2
  edge : ∀ x, 0 ≤ x → |1-m t (d+x)| ≤ K*exp (-2*ν*x) ∧ |m t (d-x)| ≤ K*exp (-2*ν*x)
  slope : ∀ x, |spatialD m t x| ≤ K*farWeight d ν x

theorem Data.cost (h : Data d ε ν M K t E A n m₀) (hε : 0 < ε) (hν : 0 < ν)
    (hm : 0 < M) (hk : 0 < K) (R : ℝ → ℝ) (x : ℝ) :
    adjoint ε (drift E n m₀) (probe d ν R) (probeTime d ν R (speed ε ν A)) t x ≤
      exp (-(R t))*driftCost ν M K := by
  have he := velocity_balance (h.perturbed x) (h.profile x) h.field
    (skew_abs d ν t x) (skew_error h.edge x) (h.small x) hν
  refine (probe_adjoint hε d ν R (speed ε ν A) (drift E n m₀) t x).trans
    ((mul_le_mul_of_nonneg_right he (cut_gate ν (R t) (x-d)).1).trans ?_)
  unfold driftCost
  linarith only [mul_le_mul_of_nonneg_left (gate_decay hν.le d (R t) x)
    (show 0 ≤ ν*M*(2+2*K) by positivity)]

theorem Data.price_le (h : Data d ε ν M K t E A n m₀) (hε : 0 < ε) (hν : 0 < ν)
    (hm : 0 < M) (hk : 0 < K) (R : ℝ → ℝ) (x : ℝ) :
    Transport.price ε (diff n m₀) (drift E n m₀) (forcing E A m₀) (probe d ν R)
      (probeTime d ν R (speed ε ν A)) t x ≤
      exp (-(R t))*driftCost ν M K * |diff n m₀ t x| +
      exp (-(R t))*(14*K*|E t-A t|)*shell d ν x :=
  add_le_add (mul_le_mul_of_nonneg_right (h.cost hε hν hm hk R x) (abs_nonneg _))
    (input_cost hν.le (h.profile x) (h.slope x) hk _ _ _)

end Attract

end PeriodicFronts
