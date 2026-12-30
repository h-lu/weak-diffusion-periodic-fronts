module
public import Solutions.HighTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The dimensionless pressure and its exterior length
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

variable (h : Zone d f w)
include h

theorem Zone.price_clip (hp : 0 < p) (ha : p ≤ 9/4*distance (f.z sLow)) :
    p^2*gap d ≤ 1/160 := by
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2)
    h.near.1.le,h.decay]

theorem Zone.price_cap (hp : 0 < p) (ha : p ≤ 9/4*distance (f.z sLow)) :
    p*capLength d ≤ 3/25 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h.rho_sq (sq_nonneg p),h.price_clip hp ha]

theorem Zone.center_short (hp : center d f w ≤ 9/4*distance (f.z sLow)) :
    1-pivot d f w ≤ 101/100*(center d f w*gap d) := by
  have hc := center_pos h.near h.valid h.speed
  have hy := pivot_mem h.near h.valid h.speed
  have hr := sub_pos.mpr hy.2
  have hi := LowerPrice.mass_floor h.valid h.speed hy hc
  rw [pivot_mass h.near h.valid h.speed] at hi
  have hd : center d f w*JointMass.tariff f ≤ center d f w := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.tariff hc.le
  have he : center d f w*(1-pivot d f w) ≤ 3/25 :=
    (mul_le_mul_of_nonneg_left (pivot_cap h.near h.valid h.speed) hc.le).trans (h.price_cap hc hp)
  have hu : 22/25*(1-pivot d f w) ≤ center d f w*gap d := by
    linarith only [hi,mul_le_mul_of_nonneg_right he hr.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg (1-pivot d f w)),sq_nonneg (1-pivot d f w)]
  have hb : center d f w*(1-pivot d f w) ≤ 1/125 := by
    linarith only [mul_le_mul_of_nonneg_left hu hc.le,h.price_clip hc hp]
  linarith only [hi,mul_le_mul_of_nonneg_right hb hr.le,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (1-pivot d f w)),sq_nonneg (1-pivot d f w),hr]

theorem Zone.upper (hp : center d f w < TrialFlow.project d f w) :
    TrialFlow.project d f w ≤ 9/4*distance (f.z sLow) := by
  have hq := project_pos h.valid h.speed
  have hv := h.mass.1.trans (order_above h.near h.valid h.speed hp).2
  linarith only [(content_window h.valid h.speed hq (h.valid.level low_band)).1,
    mul_le_mul_of_nonneg_left hv hq.le,h.far]

end HighZone

end PeriodicFronts
