module
public import Solutions.EndOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Length of the actual exterior under strict projection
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

theorem edge_mass (hf : f.Valid d) :
    (1-f.z sLow)^2 * low f (f.z sLow) ≤ gap d := by
  rw [low,← mul_div_assoc,gap]
  exact div_le_div_of_nonneg_right (Ceiling.mass_lower hf low_band) Cubic.width_pos.le

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem short_below (hp : project d f w < center d f w)
    (hk : project d f w * capLength d ≤ 1/16) :
    1-f.z sLow ≤ 4 * project d f w * gap d := by
  have hz := hf.level low_band
  have hq := project_pos hf hw
  have hr := sub_nonneg.mpr hz.2.le
  have hl := local_floor hn hf hw hq ⟨hr,cap_exterior hn hf⟩ hk
  rw [shell_eq _ _ _ (strip_of_level hz),sub_sub_cancel] at hl
  have he := (velocity_anti hf hw (levels_open hz)).antitoneOn (press_pos hf hw hz) hq
    (CutCost.project_below hf hw hp ⟨hz.1,le_rfl⟩)
  rw [recover_low hf hw hz] at he
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr) hq.le
  have hb : 1 ≤ 4*project d f w*((1-f.z sLow)*low f (f.z sLow)) := by
    linarith only [hl,ha]
  linarith only [mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_left (edge_mass hf) hq.le]

theorem short_above (hp : center d f w < project d f w)
    (hk : center d f w * capLength d ≤ 1/16) :
    1-f.z sLow ≤ 4 * project d f w * gap d := by
  have hz := (order_above hn hf hw hp).1
  linarith only [hz,pivot_short hn hf hw hk,mul_le_mul_of_nonneg_right hp.le hn.1.le,
    mul_pos (project_pos hf hw) hn.1]

end EndGap

end PeriodicFronts
