module
public import Solutions.LongContributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exponential smallness of the outer interval at a putative long peak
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

structure Region (d : ℝ) (f : Shape) (w : ℝ → ℝ) : Prop where
  near : Near d
  valid : f.Valid d
  speed : Speed w
  regular : Regular f w
  basal : ∀ x ∈ levels, 1/5 ≤ press f w x
  long : 50 ≤ distance (f.z sLow)

theorem of_peak (hp : Recur.Peak d w G) (hx : 50 ≤ distance ((G 0).z sLow)) :
    Region d (G 0) w :=
  ⟨hp.near,hp.occurs.1 0,hp.speed,occurs_regular hp.occurs hp.near.low hp.speed 0,
    fun _ => EndGap.floor hp.near hp.speed hp.occurs 0,hx⟩

theorem exp_lower (h : 50 ≤ X) : 100000000*X ≤ exp X := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 36
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at he
  have ht := mul_le_mul he (add_one_le_exp (X-36))
    (show 0 ≤ X-36+1 by linarith only [h]) (exp_pos _).le
  rw [← exp_add,add_sub_cancel] at ht
  linarith only [ht,h]

variable (h : Region d f w)
include h

theorem Region.dist_pos : 0 < distance (f.z sLow) := by linarith only [h.long]

theorem Region.length : distance (f.z sLow)*(1-f.z sLow) ≤ 1/10000000 := by
  have hz := h.valid.level low_band
  have hh := (exp_lower h.long).trans (exp_le_exp.mpr
    (show distance (f.z sLow) ≤ 2*distance (f.z sLow) by linarith only [h.long]))
  have he := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz.2.le)
  rw [EndGap.exponential hz] at he
  linarith only [he,hz.2]

theorem Region.gap_bound : gap d ≤ 1/1000000 := by
  have hl := mul_le_mul_of_nonneg_right h.long (sub_nonneg.mpr (h.valid.level low_band).2.le)
  linarith only [hl,h.length,gap_le h.valid h.speed h.basal]

theorem Region.small : gap d ≤ 1/2 := by linarith only [h.gap_bound]

theorem Region.cap : distance (f.z sLow)*capLength d ≤ 1/10000000 := by
  have hl := mul_le_mul_of_nonneg_right (exp_lower h.long) (cap_spec h.near).1.1.le
  linarith only [hl,cap_decay h.near h.valid h.speed h.small h.basal]

theorem Region.tiny : capLength d ≤ 1/10000000 := by
  linarith only [h.cap,mul_le_mul_of_nonneg_right h.long (cap_spec h.near).1.1.le]

end LongRange

end PeriodicFronts
