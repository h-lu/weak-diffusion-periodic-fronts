module
public import Solutions.WeightedInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An exponential two-point test on the complete spatial line
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false
variable {d ε η t x y : ℝ} {Y : ℝ → X d} {n : ST} {K : Set (X d)} {p q : X d}

variable {a C k L E V A j u v r b : ℝ} {f : ℝ → ℝ}

structure ParabolicBound (a C : ℝ) (f g : ST) : Prop where
  elliptic : 0 < a
  pos : 0 < C
  bound : ∀ t x, |f t x| ≤ C
  joint : Continuous (Function.uncurry f)
  smooth : ∀ t, ContDiff ℝ ∞ (f t)
  time : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t
  law : ∀ t x, ∃ A : ℝ, a ≤ A ∧
    |g t x - A*deriv (deriv (f t)) x| ≤ C*(1+|deriv (f t) x|)^2

def expTest (k L b r z : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (k*(f x-b))-L*|x-z|-(x-r)^2

theorem exp_contact {z : ℝ} (hf : ContDiff ℝ ∞ f) (hx : x ≠ z)
    (hm : IsLocalMax (expTest k L b r z f) x) :
    (∃ e : ℝ, |e| = 1 ∧
      exp (k*(f x-b)) * (k*deriv f x) - L*e - 2*(x-r) = 0) ∧
    exp (k*(f x-b))*k*(deriv (deriv f) x+k*(deriv f x)^2) ≤ 2 := by
  obtain ⟨e,he,hd⟩ : ∃ e : ℝ, |e| = 1 ∧
      ∀ᶠ y in 𝓝 x, HasDerivAt (fun u => |u-z|) e y := by
    rcases hx.lt_or_gt with h|h
    · refine ⟨-1,by norm_num,?_⟩
      filter_upwards [gt_mem_nhds h] with y hy
      apply ((hasDerivAt_id' y).sub_const z).neg.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hy] with u hu
      exact abs_of_neg (sub_neg.mpr hu)
    refine ⟨1,abs_one,?_⟩
    filter_upwards [lt_mem_nhds h] with y hy
    apply ((hasDerivAt_id' y).sub_const z).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with u hu
    exact abs_of_pos (sub_pos.mpr hu)
  let g := fun u => exp (k*(f u-b))*(k*deriv f u)-L*e-2*(u-r)
  have he' (y : ℝ) := ((((hf.differentiable (by simp) y).hasDerivAt.sub_const b).const_mul k).exp)
  have h₁ : ∀ᶠ y in 𝓝 x, HasDerivAt (expTest k L b r z f) (g y) y := by
    filter_upwards [hd] with y hy
    refine (((he' y).fun_sub (hy.const_mul L)).fun_sub
      (((hasDerivAt_id' y).sub_const r).fun_pow 2)).congr_deriv ?_
    unfold g
    ring
  have h₂ : HasDerivAt g
      (exp (k*(f x-b))*k*(deriv (deriv f) x+k*(deriv f x)^2)-2) x := by
    have hv := ((smooth_derivAt (hf.contDiffAt (x := x))).differentiableAt (by simp)).hasDerivAt
    refine ((((he' x).fun_mul (hv.const_mul k)).sub_const (L*e)).fun_sub
      (((hasDerivAt_id' x).sub_const r).const_mul 2)).congr_deriv ?_
    ring
  obtain ⟨h₃,h₄⟩ := spatial_max_sign hm h₁ h₂
  exact ⟨⟨e,he,h₃⟩,sub_nonpos.mp h₄⟩


theorem exp_algebra (ha : 0 < a) (hc : 0 < C) (hk : 2 ≤ k) (hk' : 4*C+1 ≤ a*(k-2))
    (hL : L = (k+4)*V) (he : 1 ≤ E) (hv : E ≤ V) (hr : r^2 ≤ V)
    (h₁ : ∃ e : ℝ, |e| = 1 ∧ E*(k*u)-L*e-2*r = 0)
    (h₂ : E*k*(v+k*u^2) ≤ 2)
    (h₃ : a ≤ A) (h₄ : |j-A*v| ≤ C*(1+|u|)^2) : j ≤ -1 := by
  have hp := zero_lt_one.trans_le he
  have hp' : 0 < k := by linarith
  have hV := hp.trans_le hv
  have hr' : |r| ≤ V := by
    nlinarith only [hr,sq_abs r,he,hv,sq_nonneg (|r|-1)]
  have hL' : 0 < L := by rw [hL]; positivity
  have hu : 1 ≤ |u| := by
    obtain ⟨e,he',hh⟩ := h₁
    have hi := abs_sub (E*(k*u)) (2*r)
    rw [show E*(k*u)-2*r = L*e by linarith only [hh],abs_mul,he',
      abs_of_pos hL',abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hp',abs_mul,abs_of_pos
        (by norm_num : (0:ℝ)<2)] at hi
    by_contra! hx
    linarith only [hL,hi,hr',mul_lt_mul_of_pos_left hx (mul_pos hp hp'),
      mul_le_mul_of_nonneg_right hv hp'.le,hV]
  have hu' : 1 ≤ u^2 := by nlinarith only [hu,sq_abs u]
  have hn : v+k*u^2 ≤ 2 := by
    have hj : 1 ≤ E*k := one_le_mul_of_one_le_of_one_le he (by linarith)
    exact le_of_mul_le_mul_left (h₂.trans (by linarith only [hj])) (mul_pos hp hp')
  have hw : v ≤ -(k-2)*u^2 := by linarith only [hn,hu']
  have hw' : A*v ≤ a*v := mul_le_mul_of_nonpos_right h₃
    (hw.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (sq_nonneg u)))
  have hx : (1+|u|)^2 ≤ 4*u^2 := by nlinarith only [hu,sq_abs u,hu']
  linarith only [hw',mul_le_mul_of_nonneg_left hw ha.le,hu',
    mul_le_mul_of_nonneg_right hk' (sq_nonneg u),mul_le_mul_of_nonneg_left hx hc.le,
    (abs_le.mp h₄).2]

namespace ParabolicBound
variable {f g : ST}

theorem neg (h : ParabolicBound a C f g) :
    ParabolicBound a C (fun t x => -f t x) (fun t x => -g t x) := by
  refine ⟨h.elliptic,h.pos,fun t x => by simpa using h.bound t x,h.joint.neg,
    fun t => (h.smooth t).neg,fun t x => (h.time t x).neg,fun t x => ?_⟩
  obtain ⟨p,hp,he⟩ := h.law t x
  refine ⟨p,hp,?_⟩
  change |-g t x-p*deriv (deriv (-(f t))) x| ≤ C*(1+|deriv (-(f t)) x|)^2
  have hd : deriv (-(f t)) = -(deriv (f t)) := deriv.neg'
  rw [hd,deriv.neg,Pi.neg_apply,abs_neg,
    show -g t x-p* -deriv (deriv (f t)) x = -(g t x-p*deriv (deriv (f t)) x) by ring,abs_neg]
  exact he

theorem at_contact {z : ℝ} (h : ParabolicBound a C f g)
    (hk : 2 ≤ k) (hk' : 4*C+1 ≤ a*(k-2))
    (hL : L = (k+4)*V) (he : 1 ≤ exp (k*(f t x-b))) (hv : exp (k*(f t x-b)) ≤ V)
    (hr : (x-r)^2 ≤ V) (hx : x ≠ z)
    (hm : IsLocalMax (expTest k L b r z (f t)) x) : g t x ≤ -1 := by
  obtain ⟨h₁,h₂⟩ := exp_contact (h.smooth t) hx hm
  obtain ⟨A,h₃,h₄⟩ := h.law t x
  exact exp_algebra h.elliptic h.pos hk hk' hL he hv hr h₁ h₂ h₃ h₄

end ParabolicBound
end PeriodicFronts
