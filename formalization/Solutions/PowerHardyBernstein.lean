module
public import Solutions.PowerHardyPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Checking the scalar test by six Bernstein coefficients
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace PowerHardy
open TrialFlow Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def coeffs (l k u v s t r : ℝ) : Prop :=
  k ≤ l*u ∧ 5*k ≤ u+l*v ∧ 10*k ≤ v+l*s ∧
  10*k ≤ s+l*t ∧ 5*k ≤ t+l*r ∧ k ≤ r

def certify (l τ m a b k : ℝ) : Prop :=
  let i := 2*m*(1-a)+τ*m^2
  let j := a-a^2-3*b*m+2*m*a*τ
  let u := b-3*a*b+τ*(a^2+3*b*m)
  let v := 3*a*b*τ-9*b^2/4
  let w := 9*τ*b^2/4
  coeffs l k i (4*i+j) (6*i+3*j+u) (4*i+3*j+2*u+v) (i+j+u+v+w)

theorem positive_basis (h : coeffs l k u v s t r) (hx : x ∈ Icc (0:ℝ) 1) :
    k ≤ (l-(l-1)*x)*(u*(1-x)^4+v*x*(1-x)^3+s*x^2*(1-x)^2+t*x^3*(1-x)+r*x^4) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hx' := sub_nonneg.mpr hx.2
  have hx₀ := hx.1
  linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (1-x)^5 by positivity),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x*(1-x)^4 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^2*(1-x)^3 by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ x^3*(1-x)^2 by positivity),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x^4*(1-x) by positivity),
    mul_le_mul_of_nonneg_right h₅ (show 0 ≤ x^5 by positivity)]

theorem bernstein (hl : 1 ≤ l) (ht : τ ∈ Icc (0:ℝ) 1) (hm : 0 ≤ m)
    (hs : τ*m ≤ 2) (hk : 0 ≤ k) (h : certify l τ m a b k) : Fits l τ m a b k := by
  refine ⟨hl,ht,hm,hs,hk,fun x hx => ?_⟩
  unfold certify at h
  refine (positive_basis h hx).trans_eq ?_
  congr 1
  rw [poly]
  ring

theorem enlarge (h : Fits l τ m a b k) (hL : l ≤ r) (ht : τ ≤ s)
    (hs : s ≤ 1) (hm : s*m ≤ 2) : Fits r s m a b k := by
  refine ⟨h.base.trans hL,⟨h.rate.1.trans ht,hs⟩,h.start,hm,h.gain,fun x hx => ?_⟩
  have hu := h.test x hx
  have hv := nonneg_of_mul_nonneg_right (h.gain.trans hu) (divisor h.base hx.2)
  have hp : poly τ m a b x ≤ poly s m a b x := by
    rw [poly,poly]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (m+a*x+3*b*x^2/2))]
  have hr : l-(l-1)*x ≤ r-(r-1)*x := by
    linarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hx.2)]
  exact hu.trans (mul_le_mul hr hp hv (divisor (h.base.trans hL) hx.2).le)

end PowerHardy

end PeriodicFronts
