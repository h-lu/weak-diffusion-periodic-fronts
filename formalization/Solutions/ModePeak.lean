module
public import Solutions.ModeBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A scalar weighted maximum at a nonzero time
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


theorem weight_peak (hf : Differentiable ℝ f) (h₀ : f l = 0) (ha : a ∈ Icc l r)
    (hne : f a ≠ 0) (L : ℝ) :
    ∃ t ∈ Ioc l r, ∃ b C : ℝ, |b| = 1 ∧ b*f t = |f t| ∧ 0 < |f t| ∧ 0 ≤ C ∧
      exp (L*t)*C = |f t| ∧ (∀ u ∈ Icc l r, |f u| ≤ exp (L*u)*C) ∧
      L*|f t| ≤ b*deriv f t := by
  let g := fun t => exp (-(L*t))*|f t|
  have hc : Continuous g :=
    (continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hf.continuous.abs
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,ha⟩ hc.continuousOn
  have hp : 0 < g t := (mul_pos (exp_pos _) (abs_pos.mpr hne)).trans_le (hm ha)
  have ht' : l < t := ht.1.lt_of_ne (by rintro rfl; simp [g,h₀] at hp)
  have hg : exp (L*t)*g t = |f t| := by
    unfold g
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  obtain ⟨b,hb,he⟩ := Passage.orient (f t)
  refine ⟨t,⟨ht',ht.2⟩,b,g t,hb,he,hg ▸ (mul_pos (exp_pos (L*t)) hp),hp.le,hg,?_,?_⟩
  · intro u hu
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hm hu) (exp_pos (L*u)).le)
    unfold g
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  have hd := (((hasDerivAt_id' t).const_mul L).fun_neg.exp).fun_mul
    ((hf t).hasDerivAt.const_mul b)
  have hv := deriv_left_sign ht' hd.hasDerivWithinAt (by
    intro u hu
    have hw : b*f u ≤ |f u| := (le_abs_self _).trans_eq (by rw [abs_mul,hb,one_mul])
    rw [he]
    exact (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (hm (Icc_subset_Icc_right ht.2 hu)))
  rw [he] at hv
  apply (mul_le_mul_iff_right₀ (exp_pos (-(L*t)))).mp
  linarith only [hv]


end PastFlow

end Attract

end PeriodicFronts
