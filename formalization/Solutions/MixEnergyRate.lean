module
public import Solutions.MixEnergySpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact quadratic evolution after extracting the principal part
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

/-- The three lower order terms in half the time derivative.
The variable c is the common center value of the flux. -/
def hTerm (x a c H F : ℝ) :=
  H*(-2*x*a*(2*x*H-2*F) - 2*B x*a*H + 2*c) - a*(2*x*H-2*F)^2

def fTerm (x a c d F Q : ℝ) := F*(d*Q+2*x*c) - a*Q^2

def qTerm (x a c d e Q Z : ℝ) := Q*(d*Z+e*Q+2*B x*c) - a*Z^2

namespace Scales
variable (D : Scales k K)

def remainder (f g : ℝ → ℝ) (c x : ℝ) :=
  D.L*hTerm x (f x) c (shapePotential g x) (anchored g x) +
  D.N*fTerm x (f x) c (drift f x) (anchored g x) (density g x) +
  qTerm x (f x) c (transport f x) (reaction f x) (density g x) (dx (density g) x)

def velocity (F : Flow α k K l r) (t x : ℝ) :=
  F.a t x*dxx (D.E (F.g t)) x/2 +
  D.remainder (F.a t) (F.g t) (F.V t 0) x + D.pairing (F.g t) (F.j t) x

theorem E_time (F : Flow α k K l r) (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun u => D.E (F.g u) x) (2*D.velocity F t x) t := by
  have hh := ((F.potential_pde ht hx).pow 2).const_mul D.L
  have hp := ((F.primitive_pde ht hx).pow 2).const_mul D.N
  have hq := (F.density_pde ht hx).pow 2
  refine ((hh.fun_add hp).fun_add hq).congr_deriv ?_
  rw [velocity,D.dxx_E (F.g_smooth ht) (levels_open hx),operator,
    dx_potential (F.g_smooth ht) (levels_open hx)]
  unfold remainder pairing hTerm fTerm qTerm
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end Scales

end Mix

end PeriodicFronts
