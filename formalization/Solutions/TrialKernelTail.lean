module
public import Solutions.TrialCoercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint comparison of the two capped roots and their integration weights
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


theorem cutWeight_sub (ha : 0 < a) (hl : a ≤ l) (hr : a ≤ r) (hx : x ∈ Icc (0:ℝ) 1) :
    |cutWeight l x - cutWeight r x| ≤ |l-r| / a^2 := by
  have hl' := ha.trans_le hl
  have hr' := ha.trans_le hr
  refine (trim _ _ _).trans ?_
  rw [div_eq_mul_inv,div_eq_mul_inv (1-x) r,← mul_sub,inv_sub_inv hl'.ne' hr'.ne',abs_mul,
    abs_div,abs_sub_comm r,abs_of_pos (mul_pos hl' hr'),abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ |l-r| / (l*r)) (sub_le_self _ hx.1)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha)
      (by rw [sq]; exact mul_le_mul hl hr ha.le hl'.le))

def driftBound (f : Shape) (w : ℝ → ℝ) (a b : ℝ) :=
  2 * (1/a) / inverse f w 1 b

def kernelBound (d : ℝ) (f : Shape) (w : ℝ → ℝ) (a b : ℝ) :=
  driftBound f w a b / (floorWidth d a)^2

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem width_change (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x)
    (hp : p ∈ Icc a b) (hy : y ∈ Icc (f.z sLow) 1) :
    |(trial d f w).W 1 p - (trial d f w).W y p| ≤ driftBound f w a b * (1-y) := by
  have he := ha.trans_le hp.1
  have hb := he.trans_le hp.2
  have hu := ext_level hf hy
  have hq := raw_closed_pos hn hf hw he hy
  have hh := length_control hf hw he hn.1 hq
  rw [show gap d - (mass f w p (1-y) + (gap d - actualMass f (1-y))) =
    actualMass f (1-y) - mass f w p (1-y) by ring] at hh
  have hk := bounded_diff (tail_bound hf hw ha hl hu) (trial_bound hf hw ha hp.1 hu)
  rw [W_eq,W_eq,raw_one,cross,sub_sub_cancel]
  refine (trim _ _ _).trans ?_
  rw [driftBound,div_mul_eq_mul_div,le_div_iff₀ (inv_one hf hw hb)]
  have hi := (inv_anti hf hw (right_mem_Icc.mpr zero_le_one)).antitoneOn he hb hp.2
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans
    ((hh.trans hk).trans_eq (by ring))

theorem kernel_change (ha : 0 < a) (hl : ∀ x ∈ levels, a ≤ press f w x)
    (hp : p ∈ Icc a b) (hy : y ∈ Icc (f.z sLow) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |cutWeight ((trial d f w).W 1 p) x - cutWeight ((trial d f w).W y p) x| ≤
      kernelBound d f w a b * (1-y) := by
  have h₁ := width_lower hn hf hw ha hl hp.1 (right_mem_Icc.mpr (hy.1.trans hy.2))
  have h₂ := width_lower hn hf hw ha hl hp.1 hy
  rw [kernelBound,div_mul_eq_mul_div]
  exact (cutWeight_sub (floor_pos hn ha) h₁ h₂ hx).trans
    (div_le_div_of_nonneg_right (width_change hn hf hw ha hl hp hy) (sq_nonneg _))

theorem kernelBound_pos (ha : 0 < a) (hb : 0 < b) :
    0 < kernelBound d f w a b :=
  div_pos (div_pos (mul_pos two_pos (one_div_pos.mpr ha)) (inv_one hf hw hb))
    (sq_pos_of_pos (floor_pos hn ha))

end TrialFlow

end PeriodicFronts
