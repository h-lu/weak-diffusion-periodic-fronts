module
public import Solutions.LongReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The possible change of a projected column on the increasing part of the speed
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LateTrace
open TrialFlow Stationary TraceCost Sweep
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U F : ℝ → ℝ} {i j : ℝ}

theorem column_lower (hz : z ∈ levels) (hx : x ∈ Icc 0 z) :
    log (1+z) ≤ firstCol z x := by
  rw [col_log z (shorter hz hx)]
  have he : B x ≤ 1 := by unfold B; linarith only [sq_nonneg x]
  have hv := log_nonpos (B_pos (levels_open (shorter hz hx))).le he
  linarith only [hv]

theorem log_short (hz : z ∈ levels) (he : z ≤ 1/2) :
    distance z ≤ 2*log (1+z) := by
  have hi : 0 < 1+z := add_pos_of_pos_of_nonneg one_pos hz.1
  have hh : 1 ≤ (1-z)*(1+z)^2 := by
    linarith only [mul_nonneg hz.1 (sub_nonneg.mpr he),
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz.2.le)]
  have hu := log_nonneg hh
  rw [log_mul (sub_pos.mpr hz.2).ne' (by positivity),log_pow,Nat.cast_ofNat] at hu
  rw [Reset.distance_log hz]
  linarith only [hu,log_nonneg (show 1 ≤ 1+z by linarith only [hz.1])]

theorem log_long (he : 1/2 ≤ z) : 359/1000 ≤ log (1+z) := by
  have hl := log_le_log (by norm_num : (0:ℝ) < 3/2)
    (show 3/2 ≤ 1+z by linarith only [he])
  have hm := log_mul (by norm_num : (3:ℝ)/2 ≠ 0) (by norm_num : (4:ℝ)/3 ≠ 0)
  rw [show (3:ℝ)/2*(4/3) = 2 by norm_num] at hm
  linarith only [hm,hl,Real.log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]

theorem col_ratio (hz : z ∈ levels) (hx : x ∈ Icc 0 z) (hy : y ∈ Icc 0 z)
    (hxy : x ≤ y) (hd : distance y-distance x ≤ 713/1000) :
    firstCol z y ≤ 3*firstCol z x := by
  have hh := column_lower hz hx
  rcases le_total z (1/2) with he|he
  · linarith only [col_le hz hy,log_short hz he,hh,col_nonneg hz hx]
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hx.1)
    (add_le_add_right hxy 1)
  have hi : firstCol z y-firstCol z x ≤ distance y-distance x := by
    unfold firstCol tailLog
    linarith only [hl]
  linarith only [hi,hh,hd,log_long he]

end LateTrace

end PeriodicFronts
