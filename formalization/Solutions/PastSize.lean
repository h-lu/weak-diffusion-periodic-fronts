module
public import Solutions.PastHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Normalized pointwise bounds from the actual graph distance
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

variable {Z : ℝ → X d} {V₀ : Vector}

structure Vector.Size (V : Vector) (C t : ℝ) : Prop where
  field : |V.e t| ≤ C
  mass : ∀ x, |V.G t x| ≤ C
  first : ∀ x, |V.h t x| ≤ C
  second : ∀ x, |V.k t x| ≤ C
  holder : ∀ x y, |V.k t x - V.k t y| ≤ C*√|x-y|

theorem Vector.Size.weaken (h : V₀.Size C t) (he : C ≤ K) : V₀.Size K t :=
  ⟨h.field.trans he,fun x => (h.mass x).trans he,fun x => (h.first x).trans he,
    fun x => (h.second x).trans he,fun x y => (h.holder x y).trans
      (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))⟩

theorem secant_size (hy : Slice ε η Y n t) (hz : Slice ε η Z m₀ t)
    (ha : 0 < a) (hd : dist (Y t) (Z t) ≤ C*a) : (secant a Y Z n m₀).Size (8*C) t := by
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (dist_nonneg.trans hd) ha
  have hh := (JetBounds.of_states hy.smooth hz.smooth hy.ae hz.ae).weaken hd
  have he : deriv (n t-m₀ t) = fun x => deriv (n t) x-deriv (m₀ t) x :=
    funext fun x => deriv_sub (hy.smooth.differentiable (by norm_num) x)
      (hz.smooth.differentiable (by norm_num) x)
  constructor
  · rw [secant,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    exact ((field_part _ _).trans hd).trans (by linarith only [mul_nonneg hc ha.le])
  · intro x
    rw [secant,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    linarith only [primitive_bound (Y t) (Z t) x,hd,dist_nonneg (x := Y t) (y := Z t)]
  · intro x
    rw [secant,abs_div,abs_of_pos ha,div_le_iff₀ ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hi := (hh.point x).1
    rw [Pi.sub_apply] at hi
    linarith only [hi]
  · intro x
    rw [secant,abs_div,abs_of_pos ha,div_le_iff₀ ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hi := (hh.point x).2
    rw [he] at hi
    linarith only [hi]
  · intro x y
    simp only [secant,← sub_div,← mul_sub,abs_div,abs_of_pos ha,abs_mul,
      abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    rw [div_le_iff₀ ha]
    have hi := jet_holder hh x y
    rw [he] at hi
    linarith only [hi,mul_nonneg (mul_nonneg hc ha.le) (sqrt_nonneg |x-y|)]

end PastFlow

end Attract

end PeriodicFronts
