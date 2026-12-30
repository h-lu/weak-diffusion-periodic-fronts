module
public import Solutions.ProjectSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The supporting masses for both signs of the projected pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def balanceValue (d l : ℝ) := l * scaledMass d + gap d/2

def balanceWidth (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  min (1-f.z sLow) (1-cross f w (gap d) (center d f w))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem balance_pos : 0 < balanceWidth d f w :=
  lt_min (sub_pos.mpr (hf.level low_band).2) (sub_pos.mpr (center_cross hn hf hw).2)

omit hf hw in
theorem value_mono (hl : l ≤ r) : balanceValue d l ≤ balanceValue d r :=
  add_le_add (mul_le_mul_of_nonneg_right hl (scaled_pos hn).le) le_rfl

theorem tilt_int (hl : 0 ≤ l) : IntegrableOn (tilt d f w l) levels ∧
    (∫ x in levels, tilt d f w l x) =
      project d f w * (∫ x in levels, clipped (low f) l x) -
      center d f w * (∫ x in levels, clipped (comparison d f w) l x) := by
  have hi := ((actual_balance hf).integrable hl).const_mul (project d f w)
  have hj := ((comparison_balance hn hf hw).integrable hl).const_mul (center d f w)
  have he : tilt d f w l = (fun x => project d f w * clipped (low f) l x) -
      (fun x => center d f w * clipped (comparison d f w) l x) := by
    ext x
    simp only [tilt,clipped,Pi.sub_apply]
    ring
  rw [he]
  refine ⟨hi.sub hj,?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul]

theorem upper_support (hp : center d f w ≤ project d f w) :
    |project d f w - center d f w| * balanceValue d (balanceWidth d f w) ≤
      ∫ x in levels, tilt d f w (1-f.z sLow) x := by
  have hl := sub_nonneg.mpr (hf.level low_band).2.le
  have hc := (comparison_balance hn hf hw).support hl
  rw [(tilt_int hn hf hw hl).2,(actual_balance hf).contact,abs_of_nonneg (sub_nonneg.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (value_mono hn (min_le_left _ _)) (sub_nonneg.mpr hp)).trans ?_
  rw [balanceValue,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (center_pos hn hf hw).le) _

theorem lower_support (hp : project d f w ≤ center d f w) :
    |project d f w - center d f w| * balanceValue d (balanceWidth d f w) ≤
      ∫ x in levels, -tilt d f w (1-cross f w (gap d) (center d f w)) x := by
  have hl := sub_nonneg.mpr (center_cross hn hf hw).2.le
  have hc := (actual_balance hf).support hl
  rw [integral_neg,(tilt_int hn hf hw hl).2,(comparison_balance hn hf hw).contact,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hp),neg_sub]
  refine (mul_le_mul_of_nonneg_left (value_mono hn (min_le_right _ _)) (sub_nonneg.mpr hp)).trans ?_
  rw [balanceValue,sub_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (project_pos hf hw).le) _

end CutCost

end PeriodicFronts
