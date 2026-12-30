module
public import Solutions.JointTraffic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Retaining the interface pressure cost with the same exterior weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def tariff (f : Shape) := 52191/100000 * Sweep.reach f

def density (f : Shape) (x : ℝ) := (1-x)*(low f x + tariff f)

def increment (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  |press f w (f.z sLow) - project d f w|

def debit (d : ℝ) (f : Shape) (w : ℝ → ℝ) (x : ℝ) :=
  orientation (project d f w) (center d f w) * project d f w *
    ((1-x)*low f x - (1-x)*velocity f w x (project d f w)) +
      increment d f w * ((1-x)*low f x)

def total (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  cost d f w + gap d * increment d f w

variable (hf : f.Valid d) (hw : Speed w)
include hf

theorem tariff_pos : 0 < tariff f := mul_pos (by norm_num) (Sweep.reach_pos hf)

theorem density_pos (hx : x ∈ levels) : 0 < density f x :=
  mul_pos (sub_pos.mpr hx.2) (add_pos (CenterLaw.low_pos hf hx) (tariff_pos hf))

include hw

theorem signed_increment (hne : project d f w ≠ center d f w) :
    let P := project d f w
    increment d f w = orientation P (center d f w) * (press f w (f.z sLow)-P) := by
  have hx := right_mem_Icc.mpr (hf.level low_band).1
  dsimp only
  rw [increment,orientation]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_right h.not_gt,neg_one_mul,abs_of_nonpos
      (sub_nonpos.mpr (CutCost.project_below hf hw h hx))]
  rw [ite_eq_left h,one_mul,abs_of_nonneg (sub_nonneg.mpr (CutCost.project_above hf hw h hx))]

theorem point_debit (hne : project d f w ≠ center d f w) (hx : x ∈ levels) :
    debit d f w x ≤ density f x * CutCost.pressDist f w x := by
  let P := project d f w
  let e := orientation P (center d f w)
  have hh : e * (press f w (f.z sLow) - press f w x) ≤ CutCost.pressDist f w x := by
    rw [CutCost.pressDist,abs_sub_comm]
    unfold e orientation
    split
    · rw [one_mul]; exact le_abs_self _
    rw [neg_one_mul]; exact neg_le_abs _
  have hp : 0 < P := project_pos hf hw
  have hg := charge_bounds hf hw hp hx
  have hi := mul_le_mul_of_nonneg_left hg.1
    (show 0 ≤ increment d f w from abs_nonneg _)
  have hu := mul_le_mul_of_nonneg_right hh (charge_pos hf hw hp hx).le
  have hv := mul_le_mul_of_nonneg_left hg.2
    (show 0 ≤ CutCost.pressDist f w x from abs_nonneg _)
  have he := signed_increment hf hw hne
  have ht := congrArg (fun a => e*a) (charge_secant hf hw hp hx)
  change increment d f w = e * (press f w (f.z sLow)-P) at he
  rw [he] at hi
  dsimp only [transport] at ht
  have hs : e * P * (low f x-velocity f w x P) + increment d f w * low f x ≤
      (low f x + tariff f) * CutCost.pressDist f w x := by
    rw [he,tariff]
    linarith only [hi,hu,hv,ht]
  change e * P * ((1-x)*low f x - (1-x)*velocity f w x P) + _ ≤ _
  rw [density]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx.2.le)]

end JointMass

end PeriodicFronts
