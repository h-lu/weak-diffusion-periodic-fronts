module
public import Solutions.GaugeEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Improvement of the endpoint decay for an entire past history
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

namespace Barrier
variable {α β p₀ : ℝ}


theorem super (he : 0 < ε) (hK : 0 < K) (hd : 0 < δ) (hC : 0 ≤ C)
    (ht : t ≤ r) (hx : x ∈ openLevels) (hp : B x/K ≤ p₀) :
    ε*(damping K*C)*cap weight x ≤ -(ε*damping K*δ)*cap (1/2) x -
      ε*p₀^2*deriv (deriv (bound ε K δ r C t)) x := by
  have hh := height_ge he hK hd ht
  have hv := gain hK (Or.inl rfl) hx hp
  have hu := gain hK (Or.inr rfl) hx hp
  have h₁ := mul_le_mul_of_nonneg_left hv (mul_pos he (hd.trans_le hh)).le
  have h₂ := mul_le_mul_of_nonneg_left hu (mul_nonneg he.le hC)
  have h₃ := mul_le_mul_of_nonneg_left hh
    (mul_pos (mul_pos he (damping_pos hK)) (positive (1/2) hx)).le
  rw [second _ _ _ _ _ _ hx]
  linarith only [h₁,h₂,h₃]

theorem past (he : 0 < ε) (hk : 0 < k) (hK : 0 < K) (hL : 0 ≤ L)
    (hc : ∀ S, ContinuousOn (Function.uncurry n) (S ×ˢ openLevels))
    (hb : ∀ u ≤ r, ∀ x ∈ openLevels, |n u x| ≤ 2*√(B x))
    (hp : ∀ u, ∀ x ∈ openLevels, inverseSlope Q u x ∈ Icc (B x/K) (B x/k))
    (hm : ∀ u ≤ r, Zoom.Motion ε L Q n u) (hx : x ∈ openLevels) :
    |n r x| ≤ (supply k*L/damping K)*cap weight x := by
  let C := supply k*L/damping K
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (supply_pos hk).le hL) (damping_pos hK).le
  have hu : damping K*C = supply k*L := mul_div_cancel₀ _ (damping_pos hK).ne'
  apply le_of_forall_pos_le_add
  intro δ hd
  let l := leftEnd ε K δ r
  have hl : l ≤ r := (interval he hK hd r).1
  have hv : ∀ u ∈ Icc l r, ∀ y ∈ openLevels, |n u y| ≤ bound ε K δ r C u y := by
    refine primitive_barrier (hc _) (continuous _ _ _ _ _ _)
      (fun u ht => hb u ht.2) (fun _ ht _ hy => nonneg he hK hd hC ht.2 hy)
      (fun _ hy => (hb l hl _ hy).trans (start he hK hd hC r hy)) ?_
    intro u ht y hy
    have hm' := hm u ht.2.le
    have hp' := hp u y hy
    obtain ⟨v,hv,hv'⟩ := pointwise hm' he hk hy ((div_pos (B_pos hy) hK).le.trans hp'.1) hp'.2
    refine ⟨hm'.1,spatial _ _ _ _ _ _,v,_,ε*inverseSlope Q u y^2,hv,
      (derivative _ _ _ _ _ _ _).hasDerivWithinAt,mul_nonneg he.le (sq_nonneg _),?_⟩
    have hh := super he hK hd hC ht.2.le hy hp'.1
    rw [hu] at hh
    exact hv'.trans hh
  have h := hv r (right_mem_Icc.mpr hl) _ hx
  rw [finish] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right hd.le (sqrt_le_one.mpr (B_le_one _))))


end Barrier

end Gauge

end PastFlow

end Attract

end PeriodicFronts
