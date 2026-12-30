module
public import Solutions.ModeProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One-sided derivatives in the doubled variable test on a finite strip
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

namespace PastFlow
open Strong
variable {f g : ℝ → ℝ} {i j N : ℕ} {n m₀ : ST} {B₀ : ℝ} {W : Window}

open ParabolicBound
variable {F₁ F₂ : ST}

structure Strip (a C l r : ℝ) (f g : ST) : Prop where
  elliptic : 0 < a
  pos : 0 < C
  bound : ∀ t ∈ Icc l r, ∀ x, |f t x| ≤ C
  joint : Continuous (Function.uncurry f)
  smooth : ∀ t, ContDiff ℝ ∞ (f t)
  time : ∀ t ∈ Ioc l r, ∀ x, HasDerivWithinAt (fun s => f s x) (g t x) (Iic t) t
  law : ∀ t ∈ Ioc l r, ∀ x, ∃ A : ℝ, a ≤ A ∧
    |g t x - A*deriv (deriv (f t)) x| ≤ C*(1+|deriv (f t) x|)^2

namespace Strip
variable {f g : ST}

theorem neg (h : Strip a C l s f g) :
    Strip a C l s (fun t x => -f t x) (fun t x => -g t x) := by
  refine ⟨h.elliptic,h.pos,fun t ht x => by simpa using h.bound t ht x,h.joint.neg,
    fun t => (h.smooth t).neg,fun t ht x => (h.time t ht x).neg,fun t ht x => ?_⟩
  obtain ⟨p,hp,he⟩ := h.law t ht x
  refine ⟨p,hp,?_⟩
  change |-g t x-p*deriv (deriv (-(f t))) x| ≤ C*(1+|deriv (-(f t)) x|)^2
  have hd : deriv (-(f t)) = -(deriv (f t)) := deriv.neg'
  rw [hd,deriv.neg,Pi.neg_apply,abs_neg,
    show -g t x-p* -deriv (deriv (f t)) x = -(g t x-p*deriv (deriv (f t)) x) by ring,abs_neg]
  exact he

theorem at_contact (h : Strip a C l s f g) (ht : t ∈ Ioc l s)
    (hk : 2 ≤ k) (hk' : 4*C+1 ≤ a*(k-2))
    (hL : L = (k+4)*V) (he : 1 ≤ exp (k*(f t x-b))) (hv : exp (k*(f t x-b)) ≤ V)
    (hr : (x-r)^2 ≤ V) (hx : x ≠ z)
    (hm : IsLocalMax (expTest k L b r z (f t)) x) : g t x ≤ -1 := by
  obtain ⟨h₁,h₂⟩ := exp_contact (h.smooth t) hx hm
  obtain ⟨A,h₃,h₄⟩ := h.law t ht x
  exact exp_algebra h.elliptic h.pos hk hk' hL he hv hr h₁ h₂ h₃ h₄

theorem doubled_cont (h : Strip a C l R f g) (k L t x z : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => doubled f k L t x z p.1 p.2.1 p.2.2) := by
  have h₁ : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1) :=
    h.joint.comp (continuous_fst.prodMk continuous_snd.fst)
  have h₂ : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.2) :=
    h.joint.comp (continuous_fst.prodMk continuous_snd.snd)
  exact ((((Real.continuous_exp.comp (continuous_const.mul (h₁.sub h₂))).sub
      (continuous_const.mul (continuous_snd.fst.sub continuous_snd.snd).abs)).sub
    ((continuous_snd.fst.sub continuous_const).pow 2)).sub
    ((continuous_snd.snd.sub continuous_const).pow 2)).add (continuous_fst.sub continuous_const)

theorem doubled_time (h : Strip a C l R f g) (hs : s ∈ Ioc l R) (ht : r < s)
    (hk : 2 ≤ k) (he : 1 ≤ exp (k*(f s u-f s v)))
    (hu : g s u ≤ -1) (hv : -g s v ≤ -1)
    (hm : ∀ l ∈ Icc r s, doubled f k L t x z l u v ≤ doubled f k L t x z s u v) :
    False := by
  have hd := (((((((h.time s hs u).fun_sub (h.time s hs v)).const_mul k).exp).sub_const
    (L*|u-v|)).sub_const ((u-x)^2)).sub_const ((v-z)^2)).fun_add
      (((hasDerivAt_id' s).sub_const t).hasDerivWithinAt (s := Iic s))
  have hh := deriv_left_sign ht (hd.mono Icc_subset_Iic_self) hm
  have hp : 1 ≤ exp (k*(f s u-f s v))*k :=
    one_le_mul_of_one_le_of_one_le he (by linarith)
  have hl : g s u-g s v ≤ -2 := by linarith
  linarith only [hh,hp,mul_le_mul_of_nonneg_left hl (zero_le_one.trans hp)]

theorem exp_bound (h : Strip a C l R f g) (hk : 2 ≤ k) (ht : t ∈ Icc l R) (u v : ℝ) :
    exp (k*(f t u-f t v)) ≤ exp (2*k*C) := by
  apply exp_le_exp.mpr
  have hh : f t u-f t v ≤ 2*C := by
    linarith only [(abs_le.mp (h.bound t ht u)).2,(abs_le.mp (h.bound t ht v)).1]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ k by linarith)]

end Strip

end PastFlow

end Attract

end PeriodicFronts
