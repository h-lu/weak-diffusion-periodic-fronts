module
public import Solutions.HighPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Power potential parameters for pressure above the center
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

def widthCap (d : ℝ) (p : ℝ) := 77/50*(p*gap d)

variable (h : Zone d f w)
include h

theorem Zone.floor_ratio (hq : 4 ≤ p) : 10 ≤ p/(1/Ceiling.scaled d) := by
  have he := Ceiling.scaled_pos h.near.low
  rw [one_div,div_inv_eq_mul]
  exact (by norm_num : (10:ℝ) ≤ 4*(5/2)).trans
    (mul_le_mul hq h.ceiling.1 (by norm_num) (by linarith only [hq]))

theorem Zone.width_fit (hq : 4 ≤ p) (hu : p ≤ 9/4*distance (f.z sLow))
    (hr : 1-f.z sLow ≤ 101/100*(p*gap d)) :
    PowerHardy.FitWidth d f (1/Ceiling.scaled d) p (3/5) (widthCap d p) (widthCap d p) p := by
  have hq' : 0 < p := by linarith only [hq]
  have hd := h.near.1
  have hh := mul_pos hq' hd
  have ht : 0 < widthCap d p := mul_pos (by norm_num) hh
  have he := (le_div_iff₀ (one_div_pos.mpr (Ceiling.scaled_pos h.near.low))).mp (h.floor_ratio hq)
  have hv : 99/100 ≤ 1-p*widthCap d p := by
    unfold widthCap
    linarith only [h.price_clip hq' hu]
  have hs := mul_le_mul_of_nonneg_right hv ht.le
  have hm : p*gap d+(1-f.z sLow)/2 ≤ (1-p*widthCap d p)*widthCap d p := by
    refine le_trans ?_ hs
    unfold widthCap
    linarith only [hr,hh]
  refine ⟨ht,hq'.le,?_,by linarith only [hv],Or.inr hm,hm,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h.tariff hq'.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1-3/5))
  unfold widthCap
  linarith only [hr,hh,mul_le_mul_of_nonneg_right he hd.le]

variable (hp : center d f w < TrialFlow.project d f w)
include hp

theorem Zone.upper_radius :
    1-f.z sLow ≤ 101/100*(TrialFlow.project d f w*gap d) := by
  have he := (order_above h.near h.valid h.speed hp).1
  linarith only [he,h.center_short (hp.le.trans (h.upper hp)),
    mul_le_mul_of_nonneg_right hp.le h.near.1.le]

theorem Zone.upper_shell :
    985/1000 ≤ 1 + (1/4-center d f w*JointMass.tariff f)*
      ((1-pivot d f w)+(1-f.z sLow)) := by
  have hc := center_pos h.near h.valid h.speed
  have hr := sub_pos.mpr (h.valid.level low_band).2
  have hy := sub_pos.mpr (pivot_mem h.near h.valid h.speed).2
  have hm := hp.le.trans (h.upper hp)
  linarith only [mul_le_mul_of_nonneg_left (h.center_short hm) hc.le,
    h.price_clip hc hm,hr,hy,
    mul_le_mul_of_nonneg_left (order_above h.near h.valid h.speed hp).1 hc.le,
    mul_le_mul_of_nonneg_left h.tariff (mul_pos hc (add_pos hy hr)).le]

end HighZone

end PeriodicFronts
