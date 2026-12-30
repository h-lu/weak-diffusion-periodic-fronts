module
public import Solutions.EndTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Signed velocity loss measured by the smooth transform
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

def offset (f : Shape) (w : ℝ → ℝ) (p y : ℝ) :=
  tilt p (press f w y) - tilt p (press f w (f.z sLow))

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem velocity_change (hy : y ∈ levels) (hp : 0 < p) (hpq : p ≤ q) :
    (1-y)*(velocity f w y p - velocity f w y q) ≤ 1/p - 1/q := by
  have he := (velocity_anti hf hw (levels_open hy)).antitoneOn hp (hp.trans_le hpq) hpq
  exact (mul_le_mul_of_nonneg_right (Green.B_lower hy) (sub_nonneg.mpr he)).trans
    (CutCost.velocity_secant hf hw hy hp hpq)

theorem lost_above (hy : y ∈ levels) (hp : 0 < p) (ht : 1/5 ≤ press f w y)
    (hs : p ≤ press f w (f.z sLow)) :
    p^2 * ((1-y)*(low f y - velocity f w y p)) ≤ cost (offset f w p y) := by
  have hv := press_pos hf hw hy
  rw [← recover_low hf hw hy]
  rcases le_total (press f w y) p with hl|hl
  · exact (mul_le_mul_of_nonneg_left (velocity_change hf hw hy hv hl)
      (sq_nonneg _)).trans (tilt_lower hp ht hl hs)
  have he := (velocity_anti hf hw (levels_open hy)).antitoneOn hp hv hl
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) (sub_nonpos.mpr he))).trans
      (cost_nonneg _)

theorem lost_below (hy : y ∈ levels) (hp : 0 < p) (hs : press f w (f.z sLow) ≤ p) :
    p^2 * ((1-y)*(velocity f w y p - low f y)) ≤ cost (offset f w p y) := by
  have hv := press_pos hf hw hy
  rw [← recover_low hf hw hy]
  rcases le_total p (press f w y) with hl|hl
  · exact (mul_le_mul_of_nonneg_left (velocity_change hf hw hy hp hl)
      (sq_nonneg _)).trans (tilt_upper hp (press_pos hf hw (hf.level low_band)) hs hl)
  have he := (velocity_anti hf hw (levels_open hy)).antitoneOn hv hp hl
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) (sub_nonpos.mpr he))).trans
      (cost_nonneg _)

omit hf hw in
theorem Regime.point (h : Regime d f w) (hne : project d f w ≠ center d f w)
    (hy : y ∈ levels) :
    let P := project d f w
    let a := center d f w
    P^2 * (orientation P a * ((1-y)*low f y - (1-y)*velocity f w y P)) ≤
      cost (offset f w P y) := by
  have hz := h.valid.level low_band
  have hp := project_pos h.valid h.speed
  dsimp only
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [orientation,ite_eq_right hl.not_gt,neg_one_mul,neg_sub,← mul_sub]
    exact lost_below h.valid h.speed hy hp
      (CutCost.project_below h.valid h.speed hl ⟨hz.1,le_rfl⟩)
  rw [orientation,ite_eq_left hl,one_mul,← mul_sub]
  exact lost_above h.valid h.speed hy hp (h.floor y hy)
    (CutCost.project_above h.valid h.speed hl ⟨hz.1,le_rfl⟩)

end EndGap

end PeriodicFronts
