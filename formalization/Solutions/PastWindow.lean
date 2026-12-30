module
public import Solutions.PastRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control of normalized differences on an interior time interval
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

variable {V₀ : Vector} {Z : ℝ → X d}

structure Vector.Control (V : Vector) (C : ℝ) (I : Set ℝ) : Prop where
  pos : 0 < C
  size : ∀ t ∈ I, V.Size C t
  field : ∀ s ∈ I, ∀ t ∈ I, |V.e s - V.e t| ≤ C*|s-t|
  mass : ∀ s ∈ I, ∀ t ∈ I, ∀ x, |V.G s x - V.G t x| ≤ C*|s-t|
  first : ∀ t ∈ I, ∀ x, HasDerivAt (V.G t) (V.h t x) x
  second : ∀ t ∈ I, ∀ x, HasDerivAt (V.h t) (V.k t x) x

theorem slope_segment (hd : ∀ t ∈ Icc l r, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Icc l r, |g t| ≤ C)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) : |f s-f t| ≤ C*|s-t| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := g) (fun z hz => (hd z hz).hasDerivWithinAt)
    (C := C) (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) ht hs

def controlCost (ε η M C : ℝ) :=
  max (8*C) (max (eCost η M (8*C)) (gCost ε M (8*C)))

theorem secant_control (hy : ∀ t ∈ Icc l r, Slice ε η Y n t)
    (hz : ∀ t ∈ Icc l r, Slice ε η Z m₀ t) (ha : 0 < a) (hc : 0 < C)
    (hd : ∀ t ∈ Icc l r, dist (Y t) (Z t) ≤ C*a)
    (he : ∀ t ∈ Icc l r, |electric Y t| ≤ M)
    (hb : ∀ t ∈ Icc l r, |electric Z t| ≤ M) :
    (secant a Y Z n m₀).Control (controlCost ε η M C) (Icc l r) := by
  have hh := fun t ht => secant_law (hy t ht) (hz t ht) a
  have hi := fun t ht => secant_size (hy t ht) (hz t ht) ha (hd t ht)
  refine ⟨lt_max_of_lt_left (by positivity),fun t ht => (hi t ht).weaken (le_max_left _ _),
    ?_,?_,fun t ht => (hh t ht).first,fun t ht => (hh t ht).second⟩
  · intro s hs t ht
    exact slope_segment (fun u hu => (hh u hu).electric) (fun u hu =>
      ((hi u hu).rateE (he u hu) (hb u hu) η).trans
        (le_max_of_le_right (le_max_left _ _))) hs ht
  · intro s hs t ht x
    exact slope_segment (f := fun u => (secant a Y Z n m₀).G u x)
      (g := fun u => (secant a Y Z n m₀).rateG ε (electric Y) n m₀ u x)
      (fun u hu => (hh u hu).mass x) (fun u hu => ((hi u hu).rateG (he u hu)
        ((hy u hu).range x) ((hz u hu).range x) ε).trans
          (le_max_of_le_right (le_max_right _ _))) hs ht

end PastFlow

end Attract

end PeriodicFronts
