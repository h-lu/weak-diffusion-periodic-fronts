module
public import Solutions.AnchorFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A comparison square for an arbitrary clipped width
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EdgeGain
open TrialFlow Radial
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cubic (hu : u ≤ 1) (hy : y ≤ u^2) :
    u * (1-u)^2 ≤ (2/25) * (2-y) := by
  linarith only [hy, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u-9/25)),
    sq_nonneg (u-47/125)]

theorem comparison (hu : u^2 ≤ t) (ht : t ≤ 1) :
    (t-u)^2 ≤ t * (1-u)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

theorem discriminant (hr : 0 < ρ) (hr' : ρ ≤ 1) (hy : 0 < y)
    (hu : 0 < u) (he : ρ*u^2 = y) (ht : t ∈ Icc (u^2) 1) :
    (y*(t-u))^2 ≤ 3*u * ((2/75)*ρ * (t*y*(2-y))) := by
  have hu' : u ≤ 1 := by nlinarith [ht.1.trans ht.2]
  have hy' : y ≤ u^2 := he ▸ mul_le_of_le_one_left (sq_nonneg u) hr'
  have ht' := (sq_pos_of_pos hu).trans_le ht.1
  calc
    _ ≤ y^2 * (t*(1-u)^2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (comparison ht.1 ht.2) (sq_nonneg _)
    _ = ρ*u*y*t * (u*(1-u)^2) := by rw [← he]; ring
    _ ≤ ρ*u*y*t * ((2/25)*(2-y)) :=
      mul_le_mul_of_nonneg_left (cubic hu' hy') (by positivity)
    _ = _ := by ring

theorem quadratic (hu : 0 < u) (hd : a^2 ≤ 3*u*b) (m v : ℝ) :
    0 ≤ a*m*v + 3/4*u*m^2 + b*v^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 3*u by positivity)
  linarith only [sq_nonneg (3/2*u*m+a*v), mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

theorem transport_bound (hr : 0 < ρ) (hr' : ρ ≤ 1) (hy : 0 < y)
    (hu : 0 < u) (he : ρ*u^2 = y) (ht : t ∈ Icc (u^2) 1) (m v : ℝ) :
    y*u*m*v - 3/4*u*m^2 ≤ t*y*m*v + 2/75*ρ * (t*(y*(2-y))*v^2) := by
  linarith only [quadratic hu (discriminant hr hr' hy hu he ht) m v]

end EdgeGain

end PeriodicFronts
