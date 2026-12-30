module
public import Solutions.TwinMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positive amplitude forces a uniform relative shift or clock error
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Twin
open Passage
variable {d k K M L C A m c s r z w b l t x y u v p q ε η ρ i a e j o δ D : ℝ}
  {f g h : ℝ → ℝ} {W V : Window} {Y Z : ℝ → X d} {n n₁ n₂ : ℤ}

namespace Family.Valid
variable {A : Family d} (h₀ : A.Valid W V k K)
include h₀

theorem bounds_ev (hs : floorS d < sLow) :
    ∃ C, 0 < C ∧ ∀ᶠ i in atTop, ∀ M, (A.H i).Bounded M → (A.H i).amp ≤ C*M := by
  obtain ⟨L,hl,he,hb⟩ := Coupling.tame_ev hs W V (h₀.good 0).pos (h₀.good 0).big
  obtain ⟨C,hc,hu⟩ := Coupling.mix_bound d W V k (h₀.good 0).big hl he
  refine ⟨C,hc,?_⟩
  filter_upwards [hb.along h₀.approach] with i hi
  exact hu _ _ _ (h₀.good i) (hi _ (h₀.good i))

theorem obstruction (hs : floorS d < sLow) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∃ t : ℝ, δ*(A.H i).amp < (A.H i).demand t := by
  obtain ⟨C,hc,hh⟩ := h₀.bounds_ev hs
  refine ⟨1/(2*C),by positivity,?_⟩
  filter_upwards [hh] with i hi
  by_contra! he
  have hu := hi _ he
  rw [← mul_assoc,show C*(1/(2*C)) = 1/2 by field_simp] at hu
  linarith only [hu,h₀.pos i]

theorem exclude (hs : floorS d < sLow)
    (he : ∀ δ > 0, ∀ᶠ i in atTop, (A.H i).Bounded (δ*(A.H i).amp)) : False := by
  obtain ⟨δ,hd,hu⟩ := h₀.obstruction hs
  obtain ⟨i,⟨t,ht⟩,hi⟩ := (hu.and (he δ hd)).exists
  exact ht.not_ge (hi t)

end Family.Valid

end Twin

end PeriodicFronts
