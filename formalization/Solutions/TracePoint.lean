module
public import Solutions.TraceCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact representation of the evaluation against a vanishing end trace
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

variable {U V : ℝ → ℝ}

theorem integrate (hab : a ≤ b) (hi : IntervalIntegrable V volume a b)
    (h : ∀ x ∈ Icc a b, ContinuousAt U x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt U (V x) x) :
    (∫ x in a..b, V x) = U b - U a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun _ hx => (h _ hx).continuousWithinAt) hd hi

theorem read_piece (hu : Smooth U) (ha : 0 ≤ a) (hb : b ∈ levels)
    (hab : a ≤ b) (c : ℝ) (h : ∀ t ∈ Ioo a b, (point x).slope t = t-c) :
    (∫ t in a..b, readAt U (point x) t) = (b-c)*U b - (a-c)*U a := by
  have hi : Icc a b ⊆ levels := fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb.2⟩
  refine integrate (U := fun t => (t-c)*U t) hab (read_int hu _ ha hb hab)
    (fun t ht => (continuousAt_id.sub_const _).mul (hu _ (hi ht)).continuousAt) ?_
  intro t ht
  unfold readAt
  rw [h t ht]
  exact ((hasDerivAt_id' t).sub_const c).fun_mul (hu.d (hi (Ioo_subset_Icc_self ht)))

theorem read_point (hu : Smooth U) (hz : z ∈ levels) (hx : x ∈ Icc 0 z) :
    read z U (point x) = U x + (z-1)*U z := by
  have hi := shorter hz hx
  rw [read,← intervalIntegral.integral_add_adjacent_intervals
    (read_int hu _ le_rfl hi hx.1) (read_int hu _ hx.1 hz hx.2),
    read_piece hu le_rfl hi hx.1 0 (by
      intro t ht
      simp [point,ht.2.le]),
    read_piece hu hx.1 hz hx.2 1 (by
      intro t ht
      simp [point,not_le.mpr ht.1])]
  ring

theorem read_end (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0) :
    read z U (point z) = 0 := by
  rw [read_point hu hz (right_mem_Icc.mpr hz.1),he,mul_zero,add_zero]

end TraceCost

end PeriodicFronts
