module
public import Solutions.GaugeWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A mean value estimate using only left derivatives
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

open Passage Twin
variable {D₀ : Twin.Coupling d} {S : Twin.Series d} {j₀ : ℤ}

variable {j₁ j₂ : ℤ} {φ ψ : ℝ → ℝ} {σ : ℝ}

namespace Gauge
variable {H₀ : Twin.Coupling d} {I : Arc} {j : ℤ}


theorem left_rate_upper (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, ∃ v, HasDerivWithinAt f v (Iic t) t ∧ v ≤ C) :
    f b - f a ≤ C*(b-a) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let u := δ/(b-a+1)
  have hp : 0 < b-a+1 := by linarith only [hab]
  have hu : 0 < u := div_pos hδ hp
  let g := fun t => f t-(C+u)*t
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (show ContinuousOn g (Icc a b) from hf.sub (continuousOn_const.mul continuousOn_id))
  rcases hs.1.eq_or_lt with he|he
  · have hl : g b ≤ g a := (hh (right_mem_Icc.mpr hab) : g b ≤ g s).trans_eq
      (congrArg g he.symm)
    have hr : u*(b-a+1) = δ := div_mul_cancel₀ _ hp.ne'
    unfold g at hl
    linarith only [hl,hr,hu]
  obtain ⟨v,hv,hv'⟩ := hd s ⟨he,hs.2⟩
  have hi := hv.fun_sub (((hasDerivAt_id' s).const_mul (C+u)).hasDerivWithinAt)
  have hm := deriv_left_sign he (hi.mono Icc_subset_Iic_self)
    (fun _ ht => hh (Icc_subset_Icc_right hs.2 ht))
  linarith only [hv',hu,hm]

theorem left_rate_bound (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, ∃ v, HasDerivWithinAt f v (Iic t) t ∧ |v| ≤ C) :
    |f b-f a| ≤ C*(b-a) := by
  have hu := left_rate_upper hab hf (C := C) (fun t ht =>
    let ⟨v,hv,hv'⟩ := hd t ht
    ⟨v,hv,(abs_le.mp hv').2⟩)
  have hl := left_rate_upper hab hf.neg (C := C) (fun t ht =>
    let ⟨v,hv,hv'⟩ := hd t ht
    ⟨-v,hv.neg,neg_le.mp (abs_le.mp hv').1⟩)
  simp only [Pi.neg_apply] at hl
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩


end Gauge

end PastFlow

end Attract

end PeriodicFronts
