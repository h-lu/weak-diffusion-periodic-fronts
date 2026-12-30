module
public import Solutions.StripCommute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Terminal estimates when the phase rate is specified from the left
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

open SpaceJet
namespace Interior
variable {ι : Type*} {A B₁ C₁ H₁ F₁ G₁ w₁ : ι → ℝ → ℝ} {D₁ : ℕ → ℝ}


def Point (a : ℝ) (D : ℕ → ℝ) (n : ST) (t : ℝ) : Prop :=
  ∃ A B₁ C₁ H₁ : ℝ → ℝ, (∀ x, a ≤ A x) ∧ Control D A ∧ Control D B₁ ∧
    Control D C₁ ∧ Control D H₁ ∧
    ∀ x, HasDerivWithinAt (fun u => n u x) (output A B₁ C₁ H₁ (n t) x) (Iic t) t

theorem apply_terminal (ha : 0 < a) (D₁ : ℕ → ℝ) (N : ℕ) :
    ∃ V C : ℝ, 0 < V ∧ 0 < C ∧ ∀ (n : ST) (f : ℝ → ℝ), Blend n f → Continuous f →
      ∀ t, (∀ u ∈ Icc (t-V) t, (∀ x, |n u x| ≤ 1) ∧
        (∃ v, HasDerivWithinAt f v (Iic u) u) ∧ Point a D₁ n u) →
      ∀ x, |iteratedDeriv N (n t) x| ≤ C := by
  obtain ⟨V,C,hV,hC,hh⟩ := terminal ha D₁ N
  refine ⟨V,C,hV,hC,fun n f h hc t ht => ?_⟩
  choose! A B₁ C₁ H₁ hu using fun u (hu : u ∈ Icc (t-V) t) => (ht u hu).2.2
  let p : Slab a D₁ := ⟨t-V,t,A,B₁,C₁,H₁,n,
    fun u h₁ => (ht u h₁).1,h.spatial,h.joint hc,fun u h₁ => (hu u h₁).1,
    fun u h₁ => ⟨(hu u h₁).2.1,(hu u h₁).2.2.1,
      (hu u h₁).2.2.2.1,(hu u h₁).2.2.2.2.1⟩,fun u h₁ =>
      h.left (ht u (Ioc_subset_Icc_self h₁)).2.1.choose_spec
        (hu u (Ioc_subset_Icc_self h₁)).2.2.2.2.2⟩
  exact hh p (sub_add_cancel t V).le

theorem Control.mono {D₂ : ℕ → ℝ} (h : Control D₁ f) (h₁ : ∀ n, D₁ n ≤ D₂ n) :
    Control D₂ f :=
  ⟨h.smooth,fun i x => (h.bound i x).trans (h₁ i)⟩

theorem control (h : ∀ i, Through i F₁) :
    ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧ ∀ i, Control D (F₁ i) := by
  choose D hD hd using fun j => (h j).bound j le_rfl
  exact ⟨D,hD,fun i => ⟨(h 0).smooth i,fun j x => (hd j i x).trans_eq (mul_one _)⟩⟩


end Interior

end PastFlow

end Attract

end PeriodicFronts
