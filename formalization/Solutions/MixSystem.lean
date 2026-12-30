module
public import Solutions.MixPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The triangular evolution in the stretched space variable
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

def drift (f : ℝ → ℝ) (x : ℝ) := dx f x - 2*x*f x
def transport (f : ℝ → ℝ) (x : ℝ) := 2*dx f x - 2*x*f x
def reaction (f : ℝ → ℝ) (x : ℝ) := dxx f x - 2*B x*f x - 2*x*dx f x

theorem flux_eq (f g : ℝ → ℝ) : flux f g = fun y => B y * (f y*density g y) := by
  funext y
  unfold flux density
  ring

theorem flux_first (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    deriv (flux f g) x = f x * dxx (anchored g) x + drift f x * density g x := by
  rw [flux_eq,product_first (f := fun y => f y*density g y)
    (hf.mul (density_smooth hg)) hx,dx_mul hf (density_smooth hg) hx,
    dxx_anchored hg.continuousOn hx,drift]
  ring

theorem flux_second (hf : Smooth f) (hg : Smooth g) (hx : x ∈ openLevels) :
    B x*deriv (deriv (flux f g)) x = f x * dxx (density g) x +
      transport f x * dx (density g) x + reaction f x * density g x := by
  rw [flux_eq,product_second (f := fun y => f y*density g y)
    (hf.mul (density_smooth hg)) hx,dxx_mul hf (density_smooth hg) hx,
    dx_mul hf (density_smooth hg) hx,transport,reaction]
  ring

namespace Flow
variable (F : Flow α k K l r)

theorem g_smooth (ht : t ∈ F.regular) : Smooth (F.g t) := F.space (by simp) ht

theorem potential_pde (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun u => shapePotential (F.g u) x)
      (F.a t x * operator (shapePotential (F.g t)) x +
        2*F.V t 0 + shapePotential (F.j t) x) t := by
  rw [potential_op (F.g_smooth ht) (levels_open hx)]
  exact (F.potential_time ht hx).congr_deriv (by ring)

theorem primitive_pde (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun u => anchored (F.g u) x)
      (F.a t x * dxx (anchored (F.g t)) x + drift (F.a t) x * density (F.g t) x +
        2*x*F.V t 0 + anchored (F.j t) x) t := by
  rw [← flux_first (F.coeff ht).smooth (F.g_smooth ht) (levels_open hx)]
  exact F.primitive_time ht hx

theorem density_pde (ht : t ∈ F.regular) (hx : x ∈ levels) :
    HasDerivAt (fun u => density (F.g u) x)
      (F.a t x * dxx (density (F.g t)) x + transport (F.a t) x * dx (density (F.g t)) x +
        reaction (F.a t) x * density (F.g t) x + 2*B x*F.V t 0 + density (F.j t) x) t := by
  rw [← flux_second (F.coeff ht).smooth (F.g_smooth ht) (levels_open hx)]
  refine ((F.equation t ht x hx).const_mul (B x)).congr_deriv ?_
  unfold V density
  ring

end Flow

end Mix

end PeriodicFronts
