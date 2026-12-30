module
public import Solutions.TrialMatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# One continuous denominator across the two sides of the actual crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


def spanAt (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  max (1-y) (min (capLength d) (raw d f w (max (f.z sLow) y) p))

theorem W_eq (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :
    (trial d f w).W y p = min (capLength d) (raw d f w y p) := by
  by_cases h : y = 1
  · subst y
    simp only [Trial.W,if_true,raw_one]
    rfl
  simp only [Trial.W,if_neg h]
  rfl

theorem span_ge (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :
    1-y ≤ spanAt d f w y p := le_max_left _ _

theorem span_pos (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) (hy : y ∈ levels) :
    0 < spanAt d f w y p := (sub_pos.mpr hy.2).trans_le (span_ge _ _ _ _ _)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem span_inside (hp : 0 < p) (hy : y ≤ f.z sLow) : spanAt d f w y p = 1-y := by
  rw [spanAt,max_eq_left hy,raw_left hf hw hp,
    max_eq_left ((min_le_right _ _).trans (sub_le_sub_left hy 1))]

include hn

theorem W_bounds (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    0 < (trial d f w).W y p ∧ 1-y ≤ (trial d f w).W y p ∧
      (trial d f w).W y p ≤ capLength d := by
  rw [W_eq]
  refine ⟨lt_min (cap_spec hn).1.1 ?_,le_min
    ((sub_le_sub_left hy.1 1).trans (cap_exterior hn hf)) ?_,min_le_left _ _⟩
  · rcases hy.2.eq_or_lt with e|h
    · rw [e,raw_one]
      exact sub_pos.mpr (cross_mem hf hw hn.1 hp).2
    exact (raw_spec hf hw hp ⟨hy.1,h⟩).1.1
  rcases hy.2.eq_or_lt with e|h
  · rw [e,sub_self,raw_one]
    exact sub_nonneg.mpr (cross_mem hf hw hn.1 hp).2.le
  exact raw_lower hf hw hp ⟨hy.1,h⟩

theorem span_outside (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    spanAt d f w y p = (trial d f w).W y p := by
  rw [spanAt,max_eq_right hy.1,← W_eq,max_eq_right (W_bounds hn hf hw hp hy).2.1]

theorem factor_eq (hp : 0 < p) (hy : y ∈ levels) :
    (trial d f w).factor y p = (1-y) / spanAt d f w y p := by
  change (if y ≤ f.z sLow then _ else _) = _
  split_ifs with h
  · rw [span_inside hf hw hp h,div_self (sub_pos.mpr hy.2).ne']
  rw [span_outside hn hf hw hp ⟨(not_le.mp h).le,hy.2.le⟩]

theorem factor_bounds (hp : 0 < p) (hy : y ∈ levels) :
    (trial d f w).factor y p ∈ Ioc (0:ℝ) 1 := by
  rw [factor_eq hn hf hw hp hy]
  have h := span_pos d f w p hy
  exact ⟨div_pos (sub_pos.mpr hy.2) h,(div_le_one h).mpr (span_ge _ _ _ _ _)⟩

end TrialFlow

end PeriodicFronts
