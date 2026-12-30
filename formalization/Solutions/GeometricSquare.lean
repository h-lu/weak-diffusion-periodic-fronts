module
public import Solutions.GeometricShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A quadratic cost for changing the pressure between two radii
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace GeometricLoss
open TrialFlow Stationary EndGap JointMass
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cost_square (hr : 0 ≤ r) (hR : 0 < ρ) (he : r ≤ ρ)
    (hp : 0 < p) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (hb : t ≤ 2*b)
    (hc : p*δ ≤ δ*u + b*ρ)
    (hs : a*u*√(r*ρ) ≤ ρ-r) (ha : 0 ≤ a)
    (hl : δ*u + t*(ρ-r) ≤ l) :
    (t*a)^2*u^2*r*(p*δ) ≤ b*l^2 := by
  have hb' : 0 ≤ b := by linarith only [ht,hb]
  have hv := mul_nonneg ht (sub_nonneg.mpr he)
  have hm := mul_le_mul_of_nonneg_left hs ht
  have hs' := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow,mul_pow,sq_sqrt (mul_nonneg hr hR.le)] at hs'
  have hx : t*(ρ-r) ≤ 2*b*ρ := by
    linarith only [mul_le_mul_of_nonneg_right hb hR.le,mul_nonneg ht hr]
  apply le_of_mul_le_mul_left _ hR
  linarith only [
    mul_le_mul_of_nonneg_right hs' (mul_nonneg hp.le hd),
    mul_le_mul_of_nonneg_left hc (sq_nonneg (t*(ρ-r))),
    mul_le_mul_of_nonneg_right hx (mul_nonneg hv (mul_nonneg hd hu)),
    mul_nonneg (mul_nonneg hR.le hb') (sq_nonneg (δ*u)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (mul_nonneg hd hu) hv) hl 2)
      (mul_nonneg hR.le hb')]

end GeometricLoss

end PeriodicFronts
