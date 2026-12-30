module
public import Solutions.TrialTailBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniformly positive denominator on the full closed level interval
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


def floorWidth (d a : ℝ) := min (capLength d) (gap d * a / 4)

theorem floor_pos (hn : Near d) (ha : 0 < a) : 0 < floorWidth d a :=
  lt_min (cap_spec hn).1.1 (div_pos (mul_pos hn.1 ha) (by norm_num))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf

theorem project_level (hy : y ≤ 1) : max (f.z sLow) y ∈ Icc (f.z sLow) 1 :=
  ⟨le_max_left _ _,max_le (hf.level low_band).2.le hy⟩

theorem ext_level (hy : y ∈ Icc (f.z sLow) 1) : y ∈ Icc (0:ℝ) 1 :=
  ⟨(hf.level low_band).1.trans hy.1,hy.2⟩

include hn hw

theorem raw_closed_pos (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    0 < mass f w p (1-y) + (gap d - actualMass f (1-y)) := by
  rcases hy.2.eq_or_lt with e|h
  · simp [e,mass_zero,actualMass,hn.1]
  exact raw_pos_rhs hf hw hp ⟨hy.1,h⟩

theorem raw_closed (hp : 0 < p) (hy : y ∈ Icc (f.z sLow) 1) :
    raw d f w y p ∈ Ioo (0:ℝ) 2 ∧
      mass f w p (raw d f w y p) = mass f w p (1-y) + (gap d - actualMass f (1-y)) :=
  solve_mass hf hw hp (raw_closed_pos hn hf hw hp hy)

theorem width_lower (ha : 0 < a) (hl : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hy : y ∈ Icc (f.z sLow) 1) :
    floorWidth d a ≤ (trial d f w).W y p := by
  rw [W_eq]
  have he := ha.trans_le hp
  refine le_min (min_le_left _ _) ?_
  rcases le_total (capLength d) (raw d f w y p) with h|h
  · exact (min_le_left _ _).trans h
  apply (min_le_right _ _).trans
  have hr := raw_closed hn hf hw he hy
  have hi : 1-raw d f w y p ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (h.trans (cap_spec hn).1.2.le),sub_le_self _ hr.1.1.le⟩
  have hb := (trial_bound hf hw ha hp hi).2
  rw [sub_sub_cancel,hr.2] at hb
  have hu := (tail_bound hf hw ha hl (ext_level hf hy)).2
  have hh := (trial_bound hf hw ha hp (ext_level hf hy)).1
  have hw' := (W_bounds hn hf hw he hy).2.1
  rw [W_eq,min_eq_right h] at hw'
  have h₀ := mul_le_mul_of_nonneg_right hw' (one_div_nonneg.mpr ha.le)
  have hm : gap d ≤ 4*(raw d f w y p * (1/a)) := by linarith only [hb,hu,hh,h₀]
  field_simp at hm
  linarith only [hm]

theorem span_lower (ha : 0 < a) (hl : ∀ y ∈ levels, a ≤ press f w y)
    (hp : a ≤ p) (hy : y ≤ 1) : floorWidth d a ≤ spanAt d f w y p := by
  have he := width_lower hn hf hw ha hl hp (project_level hf hy)
  rw [W_eq] at he
  exact he.trans (le_max_right _ _)

end TrialFlow

end PeriodicFronts
