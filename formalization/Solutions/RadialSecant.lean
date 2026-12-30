module
public import Solutions.RadialResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact secant identity linking the wall residual to the spatial derivative test
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

open Stationary Reset
variable {δ η C L N K : ℝ} {G : ℝ → Shape}

def squareSlope (u v : ℝ) := (u+v)/(u^2*v^2)

theorem square_slope_id (hu : 0 < u) (hv : 0 < v) :
    sqInv v - sqInv u = squareSlope u v * (u-v) := by
  unfold sqInv squareSlope
  field_simp
  ring

def ResidualAt (k : ℝ) (f g : Shape) (w : ℝ → ℝ) (x m L : ℝ) : Prop :=
  ∀ s ∈ band, residual k f g w x m s ≤ L * (B x * g.vel s x)^2

namespace Site
variable (p : Site d k M w f g x m)
include p

theorem secant_id (hs : s ∈ band) :
    residual k f g w x m s =
      (powerAt g x s * lap x -
        coeff f w x * squareSlope (g.vel s x) (target f g x m s) * push k x) *
      (B x * g.vel s x)^2 := by
  have hb := p.bpos
  have hu := p.valid.vel_pos hs p.level
  have hv := p.pos hs
  have ha := second_pos p.ref.valid p.ref.speed p.level
  unfold residual damping powerAt sqInv coeff meanSq squareSlope
  field_simp

theorem secant_le (he : ResidualAt k f g w x m L) (hs : s ∈ band) :
    powerAt g x s * lap x -
        coeff f w x * squareSlope (g.vel s x) (target f g x m s) * push k x ≤ L := by
  have hh := he s hs
  rw [p.secant_id hs] at hh
  exact le_of_mul_le_mul_right hh
    (sq_pos_of_pos (mul_pos p.bpos (p.valid.vel_pos hs p.level)))

theorem slope_pos (hs : s ∈ band) :
    0 < coeff f w x * squareSlope (g.vel s x) (target f g x m s) := by
  have hu := p.valid.vel_pos hs p.level
  have hv := p.pos hs
  apply mul_pos (p.ref.coeff_pos p.level)
  unfold squareSlope
  positivity

theorem coeff_identity :
    coeff f w x * meanSq f w x = 2*f.mean w 0 :=
  div_mul_cancel₀ _ (p.ref.sq_pos p.level).ne'

theorem secant_change (hs : s ∈ band) :
    coeff f w x * (sqInv (target f g x m s) - meanSq f w x) =
      coeff f w x * powerAt g x s - 2*f.mean w 0 +
      coeff f w x * squareSlope (g.vel s x) (target f g x m s) *
        (g.u x - f.u x - m) := by
  have hd : g.u x - f.u x - m = g.vel s x - target f g x m s := by
    unfold Shape.vel target velocity
    ring
  rw [hd,mul_assoc (coeff f w x) (squareSlope _ _),
    ← square_slope_id (p.valid.vel_pos hs p.level) (p.pos hs),← p.coeff_identity,powerAt]
  ring

end Site

end Radial

end PeriodicFronts
