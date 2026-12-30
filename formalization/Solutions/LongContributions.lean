module
public import Solutions.LongCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The two spatial contributions in the entropy obstruction on long intervals
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
  (h : 8/3 ≤ T) (hx : distance (f.z sLow) = T^4)
  (hp : scale T ≤ TrialFlow.project d f w*Sweep.reach f)
include hn hf hw hr h hx hp

theorem first :
    |(TrialFlow.trial d f w).first| ≤ 481/1000 * (TrialFlow.trial d f w).Ni^2 := by
  have hz := hf.level low_band
  have hv := rate hn hf hw hr h hx
  exact (hv.first hf hw hr (edge_below h hz hx) (scale_pos h) hp (threshold_pos h)
    (ratio_pos h).le (budget_le h) (hx.symm ▸ height_le h : √(distance (f.z sLow)/4+7/10) ≤
      height T)).trans (mul_le_mul_of_nonneg_right (cut_bound h hz) (sq_nonneg _))

theorem third (hq : scale T ≤ center d f w*Sweep.reach f) :
    |(TrialFlow.trial d f w).third| ≤
      |TrialFlow.project d f w - center d f w| * (51/1000 * (TrialFlow.trial d f w).Ni) := by
  have hv := rate hn hf hw hr h hx
  exact hv.third hn hf hw (scale_pos h) hp hq (threshold_pos h)
    ((budget_le h).trans (mul_le_mul_of_nonneg_left (ratio_le h) (scale_pos h).le))

theorem third_outer (hq : scale T ≤ center d f w*Sweep.reach f)
    (hu : |TrialFlow.project d f w - center d f w| ≤ 3 * (TrialFlow.trial d f w).No) :
    let b := TrialFlow.trial d f w
    |b.third| ≤ 153/1000 * b.Ni * b.No := by
  have hi := Ni_nonneg d f w
  refine (third hn hf hw hr h hx hp hq).trans ?_
  exact (mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 51/1000)
    hi)).trans_eq (by ring)

end LongRange

end PeriodicFronts
