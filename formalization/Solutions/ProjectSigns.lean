module
public import Solutions.ProjectRim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two mass comparison signs on each side of the low crossing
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

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem upper_good (hx : x ∈ levels) (hl : 0 ≤ l) (hp : center d f w ≤ project d f w)
    (hn : Near d) (h : project d f w ≤ press f w x) : tilt d f w l x ≤ 0 := by
  have he := (velocity_anti hf hw (levels_open hx)).antitoneOn (project_pos hf hw)
    (press_pos hf hw hx) h
  rw [recover_low hf hw hx] at he
  exact (tilt_upper hf hw hn hx hl hp).trans
    (mul_nonpos_of_nonneg_of_nonpos (le_min hl (sub_nonneg.mpr hx.2.le))
      (mul_nonpos_of_nonneg_of_nonpos (project_pos hf hw).le (sub_nonpos.mpr he)))

theorem lower_good (hx : x ∈ levels) (hl : 0 ≤ l) (hp : project d f w ≤ center d f w)
    (h : press f w x ≤ project d f w) : -tilt d f w l x ≤ 0 := by
  have he := (velocity_anti hf hw (levels_open hx)).antitoneOn (press_pos hf hw hx)
    (project_pos hf hw) h
  rw [recover_low hf hw hx] at he
  exact (tilt_lower hf hw hx hl hp).trans
    (mul_nonpos_of_nonneg_of_nonpos (le_min hl (sub_nonneg.mpr hx.2.le))
      (mul_nonpos_of_nonneg_of_nonpos (project_pos hf hw).le (sub_nonpos.mpr he)))

theorem upper_outer (hn : Near d) (hx : x ∈ Ico (f.z sLow) 1) (hl : 0 ≤ l)
    (hp : center d f w < project d f w) (hC : 0 < C) (h : 1/C ≤ press f w x) :
    (1+f.z sLow) * tilt d f w l x ≤ C*|press f w x - press f w (f.z sLow)| := by
  have hz := hf.level low_band
  have hy := outer_mem hf hx
  have hu := add_nonneg zero_le_one hz.1
  rcases le_total (project d f w) (press f w x) with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos hu (upper_good hf hw hy hl hp.le hn he)).trans
      (mul_nonneg hC.le (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (tilt_upper hf hw hn hy hl hp.le) hu).trans ?_
  rw [← mul_assoc,← recover_low hf hw hy]
  refine (excursion hf hw hx (press_pos hf hw hy) he hC h (project_pos hf hw).le le_rfl l).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [abs_sub_comm]
  exact (sub_le_sub_right (project_above hf hw hp (right_mem_Icc.mpr hz.1)) _).trans
    (le_abs_self _)

theorem lower_outer (hx : x ∈ Ico (f.z sLow) 1) (hl : 0 ≤ l)
    (hp : project d f w < center d f w) (hC : 0 < C) (h : 1/C ≤ project d f w) :
    (1+f.z sLow) * -tilt d f w l x ≤ C*|press f w x - press f w (f.z sLow)| := by
  have hz := hf.level low_band
  have hy := outer_mem hf hx
  have hu := add_nonneg zero_le_one hz.1
  rcases le_total (press f w x) (project d f w) with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos hu (lower_good hf hw hy hl hp.le he)).trans
      (mul_nonneg hC.le (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (tilt_lower hf hw hy hl hp.le) hu).trans ?_
  rw [← mul_assoc,← recover_low hf hw hy]
  refine (excursion hf hw hx (project_pos hf hw) he hC h (project_pos hf hw).le he l).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (sub_le_sub_left (project_below hf hw hp (right_mem_Icc.mpr hz.1)) _).trans
    (le_abs_self _)

end CutCost

end PeriodicFronts
