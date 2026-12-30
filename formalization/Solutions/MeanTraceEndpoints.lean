module
public import Solutions.MeanTraceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two endpoint tests control a continuum of reference values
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
variable {U : ℝ → ℝ}

def normSq (z : ℝ) (S : Test) (m x : ℝ) :=
  gram z (move S m x) (move S m x)

variable {S : Test}

theorem norm_mono (hz : z ∈ levels)
    (h : ∀ t ∈ Icc 0 z, (move S m x).slope t^2 ≤ (move S m y).slope t^2) :
    normSq z S m x ≤ normSq z S m y := by
  refine intervalIntegral.integral_mono_on hz.1 (gram_int _ _ le_rfl hz hz.1)
    (gram_int _ _ le_rfl hz hz.1) (fun t ht => ?_)
  unfold summand
  rw [← sq ((move S m x).slope t),← sq ((move S m y).slope t)]
  exact add_le_add (le_of_eq rfl) (mul_le_mul_of_nonneg_right (h t ht)
    (one_div_pos.mpr (B_pos (levels_open (shorter hz ht)))).le)

theorem endpoints (hz : z ∈ levels) (hs : Ordered S z) (hm : 0 ≤ m)
    (hl : 0 ≤ l) (hr : r ≤ z) (hx : x ∈ Icc l r) :
    normSq z S m x ≤ max (normSq z S m l) (normSq z S m r) := by
  have hy : x ∈ Icc 0 z := ⟨hl.trans hx.1,hx.2.trans hr⟩
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]
    exact le_max_left _ _
  have hp := hl.trans_lt h
  rcases le_total 0 (signAt S m x) with hi|hi
  · refine le_max_of_le_left (norm_mono hz (fun t ht => slope_order S hm hx.1 t ?_))
    intro ht'
    apply nonneg_of_mul_nonneg_right _ hp
    exact (mul_nonneg ht.1 hi).trans (sign_order hs hm ht ⟨ht'.2,hy.2⟩)
  refine le_max_of_le_right (norm_mono hz (fun t ht => slope_reverse S hm hx.2 t ?_))
  intro ht'
  apply nonpos_of_mul_nonpos_right _ hp
  exact (sign_order hs hm hy ⟨ht'.1.le,ht.2⟩).trans (mul_nonpos_of_nonneg_of_nonpos ht.1 hi)

theorem read_bound (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hs : Ordered S z) (hm : 0 ≤ m) (hl : 0 ≤ l) (hr : r ≤ z) (hx : x ∈ Icc l r)
    (h₁ : normSq z S m l ≤ C) (h₂ : normSq z S m r ≤ C) :
    (read z U S - m*U x)^2 ≤ cost U z*C := by
  have hi := read_square hu hz (move S m x)
  rw [move,read_mix hu hz,read_point hu hz ⟨hl.trans hx.1,hx.2.trans hr⟩,he,
    mul_zero,add_zero,one_mul,neg_mul,← sub_eq_add_neg] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((endpoints hz hs hm hl hr hx).trans (max_le h₁ h₂)) (cost_nonneg U hz))

end MeanTrace

end PeriodicFronts
