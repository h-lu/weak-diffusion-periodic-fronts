module
public import Solutions.GridInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Monotonicity of the point evaluation estimate in the ambient interval
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ObservationRate
open Stationary TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem square_eq (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (k : ℝ) :
    square z k x = MeanTrace.normSq z (MeanTrace.adjust z 0 0 k) 1 x := by
  rw [MeanTrace.price_eq hz hx]
  unfold MeanTrace.price square firstCol
  ring

theorem square_extend (hz : z ∈ levels) (hy : y ∈ levels) (he : z ≤ y)
    (hx : x ∈ Icc 0 z) (k : ℝ) : square z k x ≤ square y k x := by
  rw [square_eq hz hx, square_eq hy ⟨hx.1,hx.2.trans he⟩]
  exact MeanTrace.norm_extend hz hy he _ _ _ _ _

theorem diagonal_extend (hz : z ∈ levels) (hp : 0 < z)
    (hy : y ∈ levels) (he : z ≤ y) (hx : x ∈ Icc 0 z) (k : ℝ) :
    diag z x ≤ square y k x :=
  (diagonal hz hp hx k).trans (square_extend hz hy he hx k)

theorem corner (hz : z ∈ levels) (hp : 0 < z)
    (hy : y ∈ levels) (he : z ≤ y) (hx : x ∈ Icc 0 z)
    (hl : 0 ≤ l) (hr : r ≤ y) (hi : x ∈ Icc l r)
    (h₁ : square y k l + a ≤ H^2)
    (h₂ : square y k r + a ≤ H^2) : diag z x + a ≤ H^2 := by
  rw [← le_sub_iff_add_le] at h₁ h₂ ⊢
  exact (diagonal_extend hz hp hy he hx k).trans
    ((two_ends hy hl hr hi k).trans (max_le h₁ h₂))

end ObservationRate

end PeriodicFronts
