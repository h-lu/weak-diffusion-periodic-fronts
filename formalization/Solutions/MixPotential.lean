module
public import Solutions.MixCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial identities for the centered potential and both lower derivatives
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

theorem density_smooth (hg : Smooth g) : Smooth (density g) := B_smooth.mul hg

theorem dx_anchored (hg : ContinuousOn g openLevels) (hx : x ∈ openLevels) :
    dx (anchored g) x = density g x := by
  rw [dx,(level_primitive_deriv hg hx).deriv,density]

theorem dxx_anchored (hg : ContinuousOn g openLevels) (hx : x ∈ openLevels) :
    dxx (anchored g) x = dx (density g) x :=
  dx_congr (fun _ hy => dx_anchored hg hy) hx

theorem dx_potential (hg : Smooth g) (hx : x ∈ openLevels) :
    dx (shapePotential g) x = 2*x*shapePotential g x - 2*anchored g x := by
  have he : EqOn (fun y => B y * shapePotential g y)
      (fun y => -2 * anchored (anchored g) y) openLevels := by
    intro y hy
    have hb := B_pos hy
    dsimp only [shapePotential]
    field_simp
  have hh := he.deriv isOpen_Ioo hx
  rw [product_first (shapePotential_smooth hg) hx,
    ((level_primitive_deriv (primitive_cont hg.continuousOn) hx).const_mul _).deriv] at hh
  linarith only [hh]

def operator (f : ℝ → ℝ) (x : ℝ) := dxx f x - 2*x*dx f x - 2*B x*f x

theorem potential_op (hg : Smooth g) (hx : x ∈ openLevels) :
    operator (shapePotential g) x = -2*density g x := by
  have hh := shapePotential_smooth hg
  have hc : Smooth (fun y : ℝ => 2*y) := contDiffOn_const.mul contDiffOn_id
  unfold operator dxx
  rw [dx_congr (g := fun y => 2*y*shapePotential g y - 2*anchored g y)
    (fun _ hy => dx_potential hg hy) hx,
    dx_sub (f := fun y => 2*y*shapePotential g y) (hc.mul hh)
      (g := fun y => 2*anchored g y) (contDiffOn_const.mul (level_primitive_smooth hg)) hx,
    dx_mul hc hh hx,dx_scale (g := fun y => y) contDiffOn_id hx,dx_id,
    dx_scale (level_primitive_smooth hg) hx,dx_anchored hg.continuousOn hx]
  ring

end Mix

end PeriodicFronts
