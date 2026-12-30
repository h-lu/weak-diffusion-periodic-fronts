module
public import Solutions.HighProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic distance loss at the centered crossing
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem compare (hx : x ∈ levels) (hy : y ∈ levels) (hy' : 991/1000 ≤ y)
    (ht : 0 < t) (hr : 201/200*(1-y) ≤ t*(1-x)) :
    2*(distance x-distance y) ≤ log t := by
  have hm := log_le_log (add_pos_of_pos_of_nonneg one_pos hx.1)
    (show 1+x ≤ 201/200*(1+y) by linarith only [hx.2,hy'])
  have hn := log_le_log (mul_pos (by norm_num) (sub_pos.mpr hy.2)) hr
  rw [log_mul (by norm_num) (by linarith only [hy'])] at hm
  rw [log_mul (by norm_num) (sub_pos.mpr hy.2).ne',
    log_mul ht.ne' (sub_pos.mpr hx.2).ne'] at hn
  rw [Reset.distance_log hx,Reset.distance_log hy]
  linarith only [hm,hn]

theorem join_logs (hs : 8 ≤ s) :
    log (261/125*s) + log (39/20*s) ≤ 2*log (101/50*s) := by
  have hp : 0 < s := by linarith only [hs]
  rw [← log_mul (by positivity) (by positivity),
    ← show (↑(2:ℕ):ℝ) = 2 by norm_num,← log_pow]
  exact log_le_log (by positivity) (by linarith only [sq_nonneg s])

variable (h : Zone d f w)
include h

theorem Zone.compare (hs : 8 ≤ s)
    (he : center d f w*Sweep.reach f ≤ s) (hu : s ≤ 29/10*distance (f.z sLow)) :
    2*(distance (f.z sLow)-distance (pivot d f w)) ≤ log (39/20*s) := by
  have hz := h.valid.level low_band
  have hc := center_pos h.near h.valid h.speed
  have ht : 133/100*center d f w ≤ s := by
    linarith only [he,mul_le_mul_of_nonneg_left h.reach hc.le]
  have hv := h.center_short (by linarith only [ht,hu,h.far])
  apply HighZone.compare hz (pivot_mem h.near h.valid h.speed) h.pivot_lower
    (by linarith only [hs])
  linarith only [hv,mul_le_mul_of_nonneg_left h.size hc.le,
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hz.2.le),
    mul_pos hc (sub_pos.mpr hz.2)]

end HighZone

end PeriodicFronts
