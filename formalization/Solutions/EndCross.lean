module
public import Solutions.EndContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Center pressure and the corresponding crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def pivot (d : ℝ) (f : Shape) (w : ℝ → ℝ) := cross f w (gap d) (center d f w)

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem pivot_mem : pivot d f w ∈ levels := Ioo_subset_Ico_self (center_cross hn hf hw)

theorem pivot_cap : 1-pivot d f w ≤ capLength d :=
  (comparison_balance hn hf hw).width_le hn (velocity_mono hf hw (center_pos hn hf hw))

theorem pivot_content : content f w (center d f w) (pivot d f w) = scaledMass d :=
  (center_spec hn hf hw).2

theorem pivot_mass : mass f w (center d f w) (1-pivot d f w) = gap d :=
  cross_mass hf hw hn.1 (center_pos hn hf hw)

theorem pivot_length : center d f w * gap d ≤ 2*(1-pivot d f w) := by
  have hz := pivot_mem hn hf hw
  have he := scaled_mass_upper hf hw (center_pos hn hf hw)
    (show 1-pivot d f w ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr hz.2.le,sub_le_self _ hz.1⟩)
  rwa [pivot_mass hn hf hw] at he

theorem pivot_short (hk : center d f w * capLength d ≤ 1/16) :
    1-pivot d f w ≤ 2 * center d f w * gap d := by
  have h := local_length hn hf hw (center_pos hn hf hw)
    ⟨sub_nonneg.mpr (pivot_mem hn hf hw).2.le,pivot_cap hn hf hw⟩ hk
  rwa [pivot_mass hn hf hw] at h

theorem pivot_window (hg : gap d ≤ 1/2) :
    distance (pivot d f w) ≤ 5*center d f w ∧ center d f w ≤ 4*distance (pivot d f w) := by
  have hp := center_pos hn hf hw
  have hz := pivot_mem hn hf hw
  have he := content_window hf hw hp hz
  rw [pivot_content hn hf hw] at he
  have hm := mul_le_mul hz.2.le (reach_le hn hf) (Sweep.reach_pos hf).le zero_le_one
  constructor
  · linarith only [he.2,mul_le_mul_of_nonneg_left hm hp.le,
      mul_le_mul_of_nonneg_left (scaled_upper hn) hp.le,hp]
  linarith only [he.1,mul_le_mul_of_nonneg_left (scaled_lower hn hg) hp.le]

end EndGap

end PeriodicFronts
