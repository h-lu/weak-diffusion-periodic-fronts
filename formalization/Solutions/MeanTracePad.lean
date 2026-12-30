module
public import Solutions.MeanTraceExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Unused weight at the low crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {D : Weight}

theorem amount_mono (hx : 0 ≤ x) (h : x ≤ y) (hb : 0 ≤ b) (ha : b ≤ a) :
    amount x a b ≤ amount y a b := by
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 3) hb)

theorem Weight.pad (hf : D.Fits y C) (hy : y ∈ levels) (hz : z ∈ levels) (h : z ≤ y) :
    ∃ E : Weight, E.eval = D.eval ∧ D.edge ≤ E.edge ∧ E.Fits z C := by
  have hi : D.edge ≤ D.total y - amount z D.a D.b := by
    rw [Weight.total]
    linarith only [amount_mono hz.1 h D.shape D.center]
  let E : Weight := ⟨D.a,D.b,D.total y - amount z D.a D.b,D.shape,D.center,D.exterior.trans hi⟩
  have he : E.total z = D.total y := by
    simp only [Weight.total,E]
    ring
  refine ⟨E,rfl,hi,?_⟩
  rw [Weight.Fits,he]
  exact Passed.below hf hy hz h D.shape (D.mass hy)

theorem passed_join (t : ℝ)
    (h₁ : ∀ x ∈ Icc l t, ∃ u v k, 0 ≤ u ∧ v ≤ z ∧ x ∈ Icc u v ∧
      price z a b m k u ≤ C^2 ∧ price z a b m k v ≤ C^2)
    (h₂ : ∀ x ∈ Icc t r, ∃ u v k, 0 ≤ u ∧ v ≤ z ∧ x ∈ Icc u v ∧
      price z a b m k u ≤ C^2 ∧ price z a b m k v ≤ C^2) :
    ∀ x ∈ Icc l r, ∃ u v k, 0 ≤ u ∧ v ≤ z ∧ x ∈ Icc u v ∧
      price z a b m k u ≤ C^2 ∧ price z a b m k v ≤ C^2 := by
  intro x hx
  rcases le_total x t with he|he
  · exact h₁ _ ⟨hx.1,he⟩
  exact h₂ _ ⟨he,hx.2⟩

end MeanTrace

end PeriodicFronts
