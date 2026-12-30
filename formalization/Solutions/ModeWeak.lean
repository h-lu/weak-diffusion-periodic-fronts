module
public import Solutions.ModeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Nonstrict comparison and the second derivative test with a time penalty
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


theorem second_scale (hf : Mix.Smooth f) (b : ℝ) (hx : x ∈ openLevels) :
    deriv (deriv (fun x => b*f x)) x = b*deriv (deriv f) x := by
  have he : EqOn (deriv (fun x => b*f x)) (fun x => b*deriv f x) openLevels :=
    fun _ hy => ((Mix.diff hf hy).const_mul b).deriv
  exact (he.deriv isOpen_Ioo hx).trans ((Mix.twice hf hx).const_mul b).deriv

theorem second_sub (hf : Mix.Smooth f) (hg : Mix.Smooth g) (hx : x ∈ openLevels) :
    deriv (deriv (fun x => f x-g x)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have he : EqOn (deriv (fun x => f x-g x)) (fun x => deriv f x-deriv g x) openLevels :=
    fun _ hy => ((Mix.diff hf hy).fun_sub (Mix.diff hg hy)).deriv
  exact (he.deriv isOpen_Ioo hx).trans ((Mix.twice hf hx).fun_sub (Mix.twice hg hx)).deriv

theorem primitive_weak (hc : ContinuousOn (Function.uncurry n) (Icc l r ×ˢ openLevels))
    (hb : ∀ t ∈ Icc l r, ∀ x ∈ openLevels, n t x ≤ C * √(B x))
    (h₀ : ∀ x ∈ openLevels, n l x ≤ 0)
    (hd : ∀ t ∈ Ioo l r, ∀ x ∈ openLevels,
      Mix.Smooth (n t) ∧ ∃ v, HasDerivWithinAt (fun u => n u x) v (Iic t) t ∧
        (deriv (deriv (n t)) x ≤ 0 → v ≤ 0)) :
    ∀ t ∈ Icc l r, ∀ x ∈ openLevels, n t x ≤ 0 := by
  intro t ht x hx
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h₁ : 0 ≤ t-l := sub_nonneg.mpr ht.1
  let a := δ/(t-l+1)
  have ha : 0 < a := by unfold a; positivity
  let v := fun u y => n u y - a*(u-l)
  have hh : ∀ u ∈ Icc l r, ∀ y ∈ openLevels, v u y ≤ 0 := by
    refine primitive_compare (C := C) (hc.sub
      (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))) ?_ ?_ ?_
    · exact fun u hu y hy => (sub_le_self _ (mul_nonneg ha.le (sub_nonneg.mpr hu.1))).trans
        (hb u hu y hy)
    · intro y hy
      simpa [v] using h₀ y hy
    intro u hu y hy _
    obtain ⟨hs,q,hd',hq⟩ := hd u hu y hy
    refine ⟨hs.sub contDiffOn_const,q-a,?_,?_⟩
    · have he := (((hasDerivAt_id' u).sub_const l).const_mul a).hasDerivWithinAt (s := Iic u)
      simpa only [mul_one,v] using hd'.fun_sub he
    · intro he
      unfold v at he
      rw [second_sub hs contDiffOn_const hy] at he
      simp at he
      exact sub_neg.mpr ((hq he).trans_lt ha)
  have hu : a*(t-l+1)=δ := div_mul_cancel₀ _ (by positivity)
  rw [zero_add]
  exact (sub_nonpos.mp (hh t ht x hx)).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq hu)


end PastFlow

end Attract

end PeriodicFronts
