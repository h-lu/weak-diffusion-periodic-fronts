module
public import Solutions.ModeWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A two-sided barrier allowing a degenerate diffusion and time cuts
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

variable {Q : Positions} {E Z : ℝ → ℝ} {A : Vector} {P J : Mode}


theorem primitive_barrier
    (hc : ContinuousOn (Function.uncurry n) (Icc l r ×ˢ openLevels))
    (hc' : ContinuousOn (Function.uncurry m₀) (Icc l r ×ˢ openLevels))
    (hb : ∀ t ∈ Icc l r, ∀ x ∈ openLevels, |n t x| ≤ C * √(B x))
    (hp : ∀ t ∈ Icc l r, ∀ x ∈ openLevels, 0 ≤ m₀ t x)
    (h₀ : ∀ x ∈ openLevels, |n l x| ≤ m₀ l x)
    (hd : ∀ t ∈ Ioo l r, ∀ x ∈ openLevels, Mix.Smooth (n t) ∧ Mix.Smooth (m₀ t) ∧
      ∃ v w a : ℝ, HasDerivWithinAt (fun u => n u x) v (Iic t) t ∧
        HasDerivWithinAt (fun u => m₀ u x) w (Iic t) t ∧ 0 ≤ a ∧
        |v - a*deriv (deriv (n t)) x| ≤ w - a*deriv (deriv (m₀ t)) x) :
    ∀ t ∈ Icc l r, ∀ x ∈ openLevels, |n t x| ≤ m₀ t x := by
  have hu (b : ℝ) (h : |b| = 1) (x : ℝ) : b*x ≤ |x| :=
    (le_abs_self _).trans_eq (by rw [abs_mul,h,one_mul])
  have he (b : ℝ) (h : |b| = 1) : ∀ t ∈ Icc l r, ∀ x ∈ openLevels,
      b*n t x - m₀ t x ≤ 0 := by
    refine primitive_weak (n := fun t x => b*n t x-m₀ t x) (C := C)
      ((continuousOn_const.mul hc).sub hc')
      (fun t ht x hx => (sub_le_self _ (hp t ht x hx)).trans
        ((hu b h _).trans (hb t ht x hx)))
      (fun x hx => sub_nonpos.mpr ((hu b h _).trans (h₀ x hx))) ?_
    intro t ht x hx
    obtain ⟨hs,hs',v,w,a,hd₁,hd₂,ha,hh⟩ := hd t ht x hx
    refine ⟨(contDiffOn_const.mul hs).sub hs',_,(hd₁.const_mul b).fun_sub hd₂,?_⟩
    intro hq
    rw [second_sub (contDiffOn_const.mul hs) hs' hx,second_scale hs b hx] at hq
    have hi := mul_nonpos_of_nonneg_of_nonpos ha hq
    linarith only [hi,(hu b h _).trans hh]
  intro t ht x hx
  obtain ⟨h₁,h₂⟩ := And.intro (he 1 (by norm_num) t ht x hx) (he (-1) (by norm_num) t ht x hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩


end PastFlow

end Attract

end PeriodicFronts
