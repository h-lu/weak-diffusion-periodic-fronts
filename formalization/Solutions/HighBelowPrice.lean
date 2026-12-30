module
public import Solutions.HighAbove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided control on a lower projected pressure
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

theorem inner_distance : distance (9/10) ≤ 3/2 := by
  rw [Reset.distance_log (by constructor <;> norm_num),← log_div (by norm_num) (by norm_num)]
  have hv : log ((1+9/10)/(1-9/10)) ≤ 3 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show (3:ℝ) = (↑(3:ℕ) : ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : ((1:ℝ)+9/10)/(1-9/10) ≤ (2.7182818283:ℝ)^3).trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)
  linarith only [hv]

variable (h : Zone d f w)
include h
variable (hp : TrialFlow.project d f w < center d f w)
include hp

theorem Zone.below_price : 8 ≤ TrialFlow.project d f w := by
  have hq := project_pos h.valid h.speed
  have hz := h.valid.level low_band
  have he : 9/10 ≤ f.z sLow := by linarith only [h.crossing]
  have hr := MassDistance.remainder h.valid h.speed (by constructor <;> norm_num) hz he hq
  have hc := mul_le_mul_of_nonneg_left
    ((order_below h.near h.valid h.speed hp).2.trans h.mass.2) hq.le
  rw [MassDistance.defect] at hr
  linarith only [inner_distance,h.far,hr,hc,
    mul_le_mul_of_nonneg_left h.tariff (mul_pos hq
      (sub_pos.mpr (by linarith only [h.crossing] : 9/10 < f.z sLow))).le,
    mul_le_mul_of_nonneg_left hz.2.le hq.le]

theorem Zone.below_ceiling : TrialFlow.project d f w ≤ 22*distance (f.z sLow) := by
  have hm := (h.below_price hp).trans hp.le
  have ht := mul_le_mul_of_nonneg_right hm h.near.1.le
  have hl := pow_le_pow_left₀ (sub_nonneg.mpr (h.valid.level low_band).2.le)
    (cap_exterior h.near h.valid) 2
  have hv := log_compare (h.valid.level low_band) (pivot_mem h.near h.valid h.speed)
    (by linarith only [hl,h.rho_sq,ht,pivot_length h.near h.valid h.speed,h.near.1])
  have hh := (pivot_window h.near h.valid h.speed
    (by linarith only [h.small])).2
  linarith only [hp,hv,hh,h.far]

theorem Zone.below_clip : TrialFlow.project d f w*(1-f.z sLow) ≤ 1/500 := by
  have hz := h.valid.level low_band
  have hh : 6*distance (f.z sLow) ≤ distance (f.z sLow)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h.far
      (by linarith only [h.far] : 0 ≤ distance (f.z sLow))]
  linarith only [length hz h.far,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz.2.le),
    mul_le_mul_of_nonneg_right (h.below_ceiling hp) (sub_nonneg.mpr hz.2.le)]

end HighZone

end PeriodicFronts
