module
public import Solutions.RationalShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The joint bound for the two signed observation costs
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace RationalResponse
open TrialFlow TraceCost Sweep ShellBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem compare (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 21/40)
    (he : u ∈ Icc (0:ℝ) (1/4)) (hk : 0 ≤ k) (hk' : 2*k ≤ b) :
    (a+(1-a)*u)^2+(1-a)^2*k ≤ (b+(1-b)*u)^2+(1-b)^2*k := by
  have hp := ha.trans h
  have ht : 0 ≤ 2-2*b-(2-b)*u := by
    linarith only [hb,he.2,mul_nonneg hp he.1]
  have hv : 0 ≤ (1-u)^2*(a+b)+2*u*(1-u)-(2-a-b)*k := by
    linarith only [mul_nonneg ha (sq_nonneg (1-u)),mul_nonneg he.1 ht,hk',
      mul_nonneg (add_nonneg ha hp) hk]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hv]

theorem joint (hx : 0 ≤ x) (ha : 0 ≤ a) (he : a ≤ major x)
    (hk : b^2*low x ≤ (1/5)^2) :
    (a+(1-a)*lateBound x)^2+((1-a)*b)^2 ≤ (14/25*factor x x)^2 := by
  have hh : lateBound x ≤ 1/4 := by
    rw [lateBound,div_le_iff₀ (high_pos hx)]
    unfold high
    linarith only [mul_nonneg hx (sq_nonneg (poly x))]
  have hi := (le_div_iff₀ (low_pos hx)).mpr hk
  have hm := major_le hx
  have hu : 2*b^2 ≤ major x := by
    have ht := early_share hx
    rw [mul_div_assoc] at ht
    exact (mul_le_mul_of_nonneg_left hi zero_le_two).trans ht
  have h₁ := compare ha he hm ⟨(late_pos hx).le,hh⟩ (sq_nonneg b) hu
  have h₂ : (major x+(1-major x)*lateBound x)^2 ≤ (21/20*major x)^2 :=
    pow_le_pow_left₀ (add_nonneg (major_pos hx).le (mul_nonneg
      (by linarith only [hm]) (late_pos hx).le)) (by linarith only [late_share hx]) 2
  rw [mul_pow (1-a) b]
  exact h₁.trans ((add_le_add h₂ (mul_le_mul_of_nonneg_left hi (sq_nonneg _))).trans (energy hx))

end RationalResponse

end PeriodicFronts
