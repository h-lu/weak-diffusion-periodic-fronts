module
public import Solutions.LongDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two explicit bounds on the pressure difference above the centre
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

variable (h : Region d f w)
include h

variable (hp : center d f w < TrialFlow.project d f w)
include hp

theorem Region.jump_log (ht : 0 < t)
    (hs : 3*TrialFlow.project d f w*gap d ≤ t*(1-f.z sLow)) :
    22/25*|TrialFlow.project d f w-center d f w| ≤ log t := by
  have hu := h.center_short hp
  have hv := mul_le_mul_of_nonneg_right hp.le h.near.1.le
  have he := pivot_mem h.near h.valid h.speed
  have hz := h.valid.level low_band
  have hy : 1/3 ≤ pivot d f w := by
    linarith only [pivot_cap h.near h.valid h.speed,h.tiny]
  have hl := compare_log hz he hy ht (by linarith only [hu,hv,hs])
  have hb := MassDistance.limit h.near h.valid h.speed
  rw [abs_of_nonneg (sub_nonneg.mpr (Reset.distance_inc.monotoneOn he hz
    (order_above h.near h.valid h.speed hp).1))] at hb
  linarith only [hb,hl,JointMass.mismatch_nonneg h.near h.valid h.speed,
    mul_le_mul_of_nonneg_right h.mass (abs_nonneg (TrialFlow.project d f w-center d f w))]

theorem Region.jump_small (hs : 3/20*TrialFlow.project d f w*gap d ≤ 1-f.z sLow) :
    |TrialFlow.project d f w-center d f w| ≤ 4 := by
  have ht := h.jump_log hp (by norm_num : (0:ℝ) < 32)
    (by linarith only [hs,(h.valid.level low_band).2])
  linarith only [ht,log_32]

theorem Region.jump_square (hs : gap d ≤ 3*(1-f.z sLow)) :
    |TrialFlow.project d f w-center d f w|^2 ≤ 3/4*TrialFlow.project d f w := by
  have hq := project_pos h.valid h.speed
  have ht := h.jump_log hp (mul_pos (by norm_num : (0:ℝ) < 9) hq)
    (by linarith only [mul_le_mul_of_nonneg_left hs hq.le])
  have hi := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 22/25) (abs_nonneg _))
    (ht.trans (log_price h.project_large)) 2
  rw [mul_pow,mul_pow,sq_sqrt hq.le] at hi
  linarith only [hi,hq]

end LongRange

end PeriodicFronts
