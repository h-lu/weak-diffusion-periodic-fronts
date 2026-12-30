module
public import Solutions.TrialOptSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Oriented spatial increments at fixed width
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

def cutSlope (f : Shape) (w : ℝ → ℝ) (p l x : ℝ) := cutDiff f w p x l

theorem cutSlope_eq (f : Shape) (w : ℝ → ℝ) (p l : ℝ) :
    cutSlope f w p l = cut (fun x => velocity f w x p) l - cut (low f) l := by
  ext x
  rw [cutSlope,cutDiff,mul_sub]
  rfl

theorem interval_levels {F : ℝ → ℝ} (hi : IntegrableOn F levels)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable F volume a b := by
  have hu : IntervalIntegrable F volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr hi
  exact hu.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem cutSlope_int (hp : 0 < p) (hl : 0 < l) :
    IntegrableOn (cutSlope f w p l) levels := by
  rw [cutSlope_eq]
  exact (cut_trial_int hf hw hp hl).sub (cut_actual_int hf hl)

theorem cut_prefix (hp : 0 < p) (hl : 0 < l) (hy : y ∈ Icc (0:ℝ) 1) :
    cutValue d f w p y l =
      (∫ x in (0:ℝ)..y, cutSlope f w p l x) + cutValue d f w p 0 l := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [cutValue,cutValue,cut_tail hf hl hy,cut_tail hf hl hz,cutSlope_eq,
    intervalIntegral.integral_of_le hy.1,← integral_Ico_eq_integral_Ioc]
  simp only [Pi.sub_apply]
  rw [integral_sub ((cut_trial_int hf hw hp hl).mono_set (inside_closed hy))
      ((cut_actual_int hf hl).mono_set (inside_closed hy))]
  simp only [Green.prior,trialPart,Ico_self,Measure.restrict_empty,integral_zero_measure]
  ring

theorem cut_increment (hp : 0 < p) (hl : 0 < l)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    cutValue d f w p y l - cutValue d f w p x l = ∫ u in x..y, cutSlope f w p l u := by
  have hi := cutSlope_int hf hw hp hl
  rw [cut_prefix hf hw hp hl hy,cut_prefix hf hw hp hl hx,
    ← intervalIntegral.integral_add_adjacent_intervals
      (interval_levels hi (left_mem_Icc.mpr zero_le_one) hx) (interval_levels hi hx hy)]
  ring

end TrialFlow

end PeriodicFronts
