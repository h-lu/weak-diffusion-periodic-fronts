module
public import Solutions.SquarePrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform endpoint ratio for the averaged square pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Radial
open Cubic
variable {d k m M s t x y z u v a b c l r : ℝ} {f g : Shape} {w : ℝ → ℝ}

namespace Base
variable (h : Base d w f)
include h

theorem edge_lower (hy : y ∈ levels) :
    sec (powerAt f y sHigh) (f.vel sLow y) (f.vel sHigh y) ≤
      111/100 * highGap f w y := by
  obtain ⟨c,hc⟩ := exists_cut h.speed
  have hi : 0 < W w c := lt_trans (by norm_num) hc.positive
  have hp := span_pos h.valid
  have hm := (mean_inside h.valid h.speed hy).2
  let a := powerAt f y sHigh
  have he := total_floor h.valid hc (F := fun s => powerAt f y s-a)
    ((power_band h.valid hy).sub continuousOn_const)
    (fun _ hs => sub_nonneg.mpr ((power_strict h.valid hy).antitoneOn hs high_band hs.2))
  have hw : total f w (fun s => powerAt f y s-a) = f.travel w * highGap f w y := by
    have hh := total_shift h.valid h.speed (power_band h.valid hy) 1 (-a)
    simp only [one_mul,← sub_eq_add_neg] at hh
    rw [hh,total_power h.valid h.speed hy]
    unfold highGap a
    ring
  rw [unweighted h.valid a hy,hw] at he
  apply le_of_mul_le_mul_left _ (mul_pos hi hp)
  unfold a at he
  linarith only [he,mul_le_mul_of_nonneg_right (h.duration_bound hc) hm.le]

theorem gap_ratio (hy : y ∈ levels) :
    lowGap f w y ≤ factor (cap (scale f w)) * highGap f w y := by
  have hu := h.valid.vel_pos low_band hy
  have he : f.vel sHigh y - f.vel sLow y = span f := by unfold Shape.vel span; ring
  have hv : f.vel sLow y < f.vel sHigh y := sub_pos.mp (he.symm ▸ span_pos h.valid)
  have hi := edge_formula hu hv
  rw [he] at hi
  have hh := (div_le_iff₀ hu).mpr (h.vel_ratio hy)
  have hc := (mean_inside h.valid h.speed hy).2
  have he' : powerAt f y sLow - powerAt f y sHigh ≤
      (2+cap (scale f w)) * (111/100 * highGap f w y) := by
    have hs := h.edge_lower hy
    unfold powerAt at hs ⊢
    rw [hi]
    exact mul_le_mul (add_le_add le_rfl hh) hs
      (by have h₀ := (sec_bounds (sqInv (f.vel sHigh y)) hu hv.le).1
          rw [sub_self] at h₀
          exact h₀) (by have := h.constants.cap_pos; positivity)
  unfold factor lowGap highGap
  unfold highGap at he'
  linarith only [he']

theorem ratio (hy : y ∈ levels) :
    lowGap f w y ≤ 3 * highGap f w y ∧
    lowGap f w y * exp (growth f w) ≤ 7/2 * highGap f w y := by
  have hh := (mean_inside h.valid h.speed hy).2
  refine ⟨(h.gap_ratio hy).trans (mul_le_mul_of_nonneg_right h.constants.pressure hh.le),?_⟩
  have hu : factor (cap (scale f w))*exp (growth f w) ≤ 7/2 := h.constants.combined
  linarith only [mul_le_mul_of_nonneg_right hu hh.le,
    mul_le_mul_of_nonneg_right (h.gap_ratio hy) (exp_pos (growth f w)).le]

theorem gap_length (hy : y ∈ levels) :
    lowGap f w y * length f ≤ 7/2 * highGap f w y * span f := by
  have hl := (mean_inside h.valid h.speed hy).1
  linarith only [mul_le_mul_of_nonneg_left h.stretch_exp hl.le,
    mul_le_mul_of_nonneg_right (h.ratio hy).2 (span_pos h.valid).le]

end Base

end Radial

end PeriodicFronts
