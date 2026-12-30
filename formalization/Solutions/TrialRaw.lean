module
public import Solutions.TrialCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Solving the exterior mass correction up to the closed endpoint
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


def raw (d : ℝ) (f : Shape) (w : ℝ → ℝ) (y p : ℝ) :=
  lengthAt f w p (mass f w p (1-y) + (gap d - actualMass f (1-y)))

theorem raw_one (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :
    raw d f w 1 p = 1 - cross f w (gap d) p := by
  simp [raw,cross,mass_zero,actualMass]

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem raw_pos_rhs (hp : 0 < p) (hy : y ∈ Ico (f.z sLow) 1) :
    0 < mass f w p (1-y) + (gap d - actualMass f (1-y)) :=
  add_pos_of_pos_of_nonneg
    (mass_pos hf hw hp (strip_of_level ⟨(hf.level low_band).1.trans hy.1,hy.2⟩))
    (sub_nonneg.mpr (actual_order hf hy))

theorem raw_spec (hp : 0 < p) (hy : y ∈ Ico (f.z sLow) 1) :
    raw d f w y p ∈ Ioo (0:ℝ) 2 ∧
      mass f w p (raw d f w y p) = mass f w p (1-y) + (gap d - actualMass f (1-y)) :=
  solve_mass hf hw hp (raw_pos_rhs hf hw hp hy)

theorem raw_lower (hp : 0 < p) (hy : y ∈ Ico (f.z sLow) 1) :
    1-y ≤ raw d f w y p := by
  have h := raw_spec hf hw hp hy
  have hm := strip_of_level (show y ∈ levels from ⟨(hf.level low_band).1.trans hy.1,hy.2⟩)
  apply ((mass_inc hf hw hp).le_iff_le (Ioo_subset_Ico_self hm) (Ioo_subset_Ico_self h.1)).mp
  rw [h.2]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (actual_order hf hy))

theorem raw_left (hp : 0 < p) :
    raw d f w (f.z sLow) p = 1-f.z sLow := by
  have h := raw_spec hf hw hp (left_mem_Ico.mpr (hf.level low_band).2)
  apply (mass_inc hf hw hp).injOn (Ioo_subset_Ico_self h.1)
    (Ioo_subset_Ico_self (strip_of_level (hf.level low_band)))
  rw [h.2,actual_outside hf,sub_self,add_zero]

end TrialFlow

end PeriodicFronts
