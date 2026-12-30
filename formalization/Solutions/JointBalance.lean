module
public import Solutions.JointShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The same mass loss pays for the pressure jump and the interior mismatch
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

def radius (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  min (1-f.z sLow) (1-pivot d f w)

def mismatch (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  project d f w * |content f w (project d f w) (f.z sLow) - scaledMass d|

def cost (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  (gap d + 2*radius d f w*scaledMass d) * |project d f w - center d f w| +
    2*radius d f w * mismatch d f w
variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem radius_pos : 0 < radius d f w :=
  lt_min (sub_pos.mpr (hf.level low_band).2) (sub_pos.mpr (pivot_mem hn hf hw).2)

theorem mismatch_nonneg : 0 ≤ mismatch d f w :=
  mul_nonneg (project_pos hf hw).le (abs_nonneg _)

theorem cost_nonneg : 0 ≤ cost d f w :=
  add_nonneg (mul_nonneg (add_nonneg hn.1.le
    (mul_nonneg (mul_nonneg two_pos.le (radius_pos hn hf hw).le) (scaled_pos hn).le))
    (abs_nonneg _))
    (mul_nonneg (mul_nonneg two_pos.le (radius_pos hn hf hw).le) (mismatch_nonneg hn hf hw))

theorem above (hp : center d f w < project d f w) :
    cost d f w ≤ project d f w * (gap d - mass f w (project d f w) (1-f.z sLow)) := by
  obtain ⟨hz,hi⟩ := order_above hn hf hw hp
  have he := shell_scaled hf hw (center_pos hn hf hw) hp.le (pivot_mem hn hf hw)
    (hf.level low_band) hz
  rw [pivot_content hn hf hw,pivot_mass hn hf hw] at he
  rw [cost,radius,min_eq_left (sub_le_sub_left hz 1),mismatch,
    abs_of_pos (sub_pos.mpr hp),abs_of_nonneg (sub_nonneg.mpr hi)]
  linarith only [he]

theorem below (hp : project d f w < center d f w) :
    cost d f w ≤ project d f w * (mass f w (project d f w) (1-f.z sLow) - gap d) := by
  obtain ⟨hz,hi⟩ := order_below hn hf hw hp
  have he := shell_scaled hf hw (project_pos hf hw) hp.le (hf.level low_band)
    (pivot_mem hn hf hw) hz
  rw [pivot_content hn hf hw,pivot_mass hn hf hw] at he
  rw [cost,radius,min_eq_right (sub_le_sub_left hz 1),mismatch,
    abs_of_neg (sub_neg.mpr hp),abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith only [he]

theorem joint_bound (hne : project d f w ≠ center d f w) :
    let P := project d f w
    cost d f w ≤ P * (orientation P (center d f w) *
      (gap d - mass f w P (1-f.z sLow))) := by
  dsimp only
  rcases lt_or_gt_of_ne hne with hp|hp
  · rw [orientation,ite_eq_right hp.not_gt,neg_one_mul,neg_sub]
    exact below hn hf hw hp
  rw [orientation,ite_eq_left hp,one_mul]
  exact above hn hf hw hp

end JointMass

end PeriodicFronts
