module
public import Solutions.TraceSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common bound for all signed observations of one pressure field
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable {U : ℝ → ℝ} {S T : Set ℝ}

def controls (z : ℝ) (U : ℝ → ℝ) (a : ℝ) :=
  ∀ x ∈ Icc 0 z, ∀ C : ℝ, 0 < C → diag z x ≤ C^2 → U x ≤ a*C

theorem sup_square (h₀ : (0:ℝ) ∈ S) (h : ∀ a ∈ S, a^2 ≤ C) :
    BddAbove S ∧ 0 ≤ sSup S ∧ (sSup S)^2 ≤ C := by
  have hs : ∀ a ∈ S, a ≤ √C := fun _ ha => le_sqrt_of_sq_le (h _ ha)
  have hb : BddAbove S := ⟨√C,hs⟩
  have hp := le_csSup hb h₀
  have hh := csSup_le ⟨_,h₀⟩ hs
  exact ⟨hb,hp,(pow_le_pow_left₀ hp hh _).trans_eq
    (sq_sqrt ((sq_nonneg _).trans (h _ h₀)))⟩

theorem two_sups (h₀ : (0:ℝ) ∈ S) (h₁ : (0:ℝ) ∈ T)
    (h : ∀ a ∈ S, ∀ b ∈ T, a^2 + b^2 ≤ C) :
    BddAbove S ∧ BddAbove T ∧ 0 ≤ sSup S ∧ 0 ≤ sSup T ∧
      (sSup S)^2 + (sSup T)^2 ≤ C := by
  have hp : ∀ a ∈ S, BddAbove T ∧ 0 ≤ sSup T ∧ (sSup T)^2 ≤ C-a^2 := fun a ha =>
    sup_square h₁ fun b hb => by linarith only [h a ha b hb]
  obtain ⟨hb,hu,hv⟩ := sup_square (C := C-(sSup T)^2) h₀
    fun a ha => by linarith only [(hp a ha).2.2]
  exact ⟨hb,(hp _ h₀).1,hu,(hp _ h₀).2.1,by linarith only [hv]⟩

theorem control_sup (hb : BddAbove (samples z U r)) (h₀ : 0 ≤ sSup (samples z U r)) :
    controls z (fun x => r*U x) (sSup (samples z U r)) := by
  intro x hx C hc hd
  rcases le_total (r*U x) 0 with h|h
  · exact h.trans (mul_nonneg h₀ hc.le)
  apply (div_le_iff₀ hc).mp
  exact le_csSup hb (Or.inr ⟨x,C,hx,hc,hd,div_nonneg h hc.le,(div_mul_cancel₀ _ hc.ne').le⟩)

theorem split_cost (hu : Smooth U) (hz : z ∈ levels) (hp : 0 < z) (he : U z = 0) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 ≤ cost U z ∧
      controls z U a ∧ controls z (fun x => -U x) b := by
  obtain ⟨hA,hB,ha,hb,h⟩ := two_sups (zero_sample z U 1) (zero_sample z U (-1))
    (fun _ hu' _ hv => samples_bound hu hz hp he hu' hv)
  exact ⟨_,_,ha,hb,h,by simpa only [one_mul] using control_sup hA ha,
    by simpa only [neg_one_mul] using control_sup hB hb⟩

end TraceCost

end PeriodicFronts
