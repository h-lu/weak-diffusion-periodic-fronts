module
public import Solutions.TrialOriented
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The actual pressure is the strict maximizer of the oriented primitive
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TrialFlow
open Radial Moving
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}


variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem integrand_left (hy : y ∈ levels) (hp : 0 < p) (h : p < press f w y) :
    0 < integrand d f w y p := by
  have h₀ := velocity_anti hf hw (levels_open hy) hp (press_pos hf hw hy) h
  rw [recover_low hf hw hy] at h₀
  exact mul_pos (factor_bounds hn hf hw hp hy).1 (sub_pos.mpr h₀)

theorem integrand_right (hy : y ∈ levels) (h : press f w y < p) :
    integrand d f w y p < 0 := by
  have hp := (press_pos hf hw hy).trans h
  have h₀ := velocity_anti hf hw (levels_open hy) (press_pos hf hw hy) hp h
  rw [recover_low hf hw hy] at h₀
  exact mul_neg_of_pos_of_neg (factor_bounds hn hf hw hp hy).1 (sub_neg.mpr h₀)

omit hn in
theorem integrand_press (hy : y ∈ levels) :
    integrand d f w y (press f w y) = 0 := by simp [integrand,recover_low hf hw hy]

theorem loss_pos (hy : y ∈ levels) (hp : 0 < p) (hne : p ≠ press f w y) :
    0 < ∫ q in p..press f w y, integrand d f w y q := by
  have h := press_pos hf hw hy
  have hc := integrand_p hn hf hw hy
  rcases lt_or_gt_of_ne hne with hl|hr
  · refine intervalIntegral.integral_pos hl (hc.mono (fun _ hx => hp.trans_le hx.1))
      (fun q hq => ?_) ⟨p,left_mem_Icc.mpr hl.le,integrand_left hn hf hw hy hp hl⟩
    rcases hq.2.eq_or_lt with e|e
    · rw [e,integrand_press hf hw hy]
    exact (integrand_left hn hf hw hy (hp.trans hq.1) e).le
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_pos hr (hc.neg.mono (fun _ hx => h.trans_le hx.1))
    (fun _ hq => neg_nonneg.mpr (integrand_right hn hf hw hy hq.1).le)
    ⟨p,right_mem_Icc.mpr hr.le,neg_pos.mpr (integrand_right hn hf hw hy hr)⟩

theorem loss_nonneg (hy : y ∈ levels) (hp : 0 < p) :
    0 ≤ ∫ q in p..press f w y, integrand d f w y q := by
  by_cases h : p = press f w y
  · rw [h,intervalIntegral.integral_same]
  exact (loss_pos hn hf hw hy hp h).le

theorem energy_max (hy : y ∈ levels) (hp : 0 < p) :
    (∫ q in center d f w..p, integrand d f w y q) ≤ (trial d f w).energy y := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (integrand_int hn hf hw hy (center_pos hn hf hw) hp)
    (integrand_int hn hf hw hy hp (press_pos hf hw hy))
  exact (le_add_of_nonneg_right (loss_nonneg hn hf hw hy hp)).trans_eq h

theorem energy_nonneg (hy : y ∈ levels) : 0 ≤ (trial d f w).energy y :=
  loss_nonneg hn hf hw hy (center_pos hn hf hw)

theorem energy_zero (hy : y ∈ levels) :
    (trial d f w).energy y = 0 ↔ press f w y = center d f w := by
  rw [energy_eq]
  constructor
  · intro he
    exact by_contra fun hn' => (loss_pos hn hf hw hy (center_pos hn hf hw) (Ne.symm hn')).ne' he
  intro h
  rw [h,intervalIntegral.integral_same]

theorem H_nonneg : 0 ≤ (trial d f w).H :=
  setIntegral_nonneg measurableSet_Ico (fun _ hy => energy_nonneg hn hf hw hy)

end TrialFlow

end PeriodicFronts
