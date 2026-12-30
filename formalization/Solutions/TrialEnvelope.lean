module
public import Solutions.TrialBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound for the oriented energy using the comparison velocity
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

theorem min_lower (hm : 0 ≤ m) (hl : l ∈ Icc m 1) (hx : x ∈ levels) :
    m*(1-x) ≤ min l (1-x) := by
  have h := sub_nonneg.mpr hx.2.le
  exact le_min ((mul_le_of_le_one_right hm (sub_le_self 1 hx.1)).trans hl.1)
    (mul_le_of_le_one_left h (hl.1.trans hl.2))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

theorem scaled_factor (ha : 0 < a) (hh : ∀ x ∈ levels, a ≤ press f w x)
    (hl : l ∈ Icc (floorWidth d a) 1) (hx : x ∈ levels) (hp : a ≤ p) :
    floorWidth d a ^ 2 * (trial d f w).factor x p ≤ min l (1-x) := by
  have hm := floor_pos hn ha
  rw [factor_eq hn hf hw (ha.trans_le hp) hx,sq,mul_assoc]
  apply le_trans _ (min_lower hm.le hl hx)
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [← mul_div_assoc,div_le_iff₀ (span_pos _ _ _ _ hx),mul_comm]
  exact mul_le_mul_of_nonneg_left (span_lower hn hf hw ha hh hp hx.2.le) (sub_nonneg.mpr hx.2.le)

theorem residual_bound (ha : 0 < a) (hl : 0 ≤ l) (hx : x ∈ levels)
    (hh : ∀ x ∈ levels, a ≤ press f w x) (hc : a ≤ center d f w) :
    |residual d f w l x| ≤ 1/a := by
  have hm := le_min hl (sub_nonneg.mpr hx.2.le)
  have hp := ha.trans_le hc
  have h₁ := (weight_bound hf hw hp hx).trans (one_div_le_one_div_of_le ha hc)
  have h₂ := low_weight hf hw ha hh hx
  have hv := (comparison_balance hn hf hw).pos _ hx
  have hu := (actual_balance hf).pos _ hx
  rw [residual,mul_sub]
  exact bounded_diff ⟨mul_nonneg hm hv,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hv).trans h₁⟩
    ⟨mul_nonneg hm hu,(mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans h₂.2⟩

theorem scaled_energy (ha : 0 < a) (hh : ∀ x ∈ levels, a ≤ press f w x)
    (hc : a ≤ center d f w) (hl : l ∈ Icc (floorWidth d a) 1) (hx : x ∈ levels) :
    floorWidth d a ^ 2 * (trial d f w).energy x ≤
      (press f w x-center d f w)*residual d f w l x := by
  have he := ha.trans_le hc
  have hu := press_pos hf hw hx
  have hv := (velocity_anti hf hw (levels_open hx)).antitoneOn
  have hi := integrand_int hn hf hw hx he hu
  have hm := (floor_pos hn ha).le.trans hl.1
  have hj := intervalIntegrable_const (μ := volume) (c := residual d f w l x)
    (a := center d f w) (b := press f w x)
  rw [energy_eq,← intervalIntegral.integral_const_mul,
    ← smul_eq_mul,← intervalIntegral.integral_const]
  rcases le_total (center d f w) (press f w x) with h|h
  · apply intervalIntegral.integral_mono_on h (hi.const_mul _) hj
    intro p hp
    have hp' := he.trans_le hp.1
    have hs := hv hp' hu hp.2
    rw [recover_low hf hw hx] at hs
    rw [integrand,← mul_assoc]
    exact mul_le_mul (scaled_factor hn hf hw ha hh hl hx (hc.trans hp.1))
      (sub_le_sub_right (hv he hp' hp.1) _) (sub_nonneg.mpr hs)
      (le_min hm (sub_nonneg.mpr hx.2.le))
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm
    (a := press f w x) (b := center d f w),neg_le_neg_iff]
  apply intervalIntegral.integral_mono_on h hj.symm (hi.symm.const_mul _)
  intro p hp
  have hp' := hu.trans_le hp.1
  have hs := hv hu he h
  rw [recover_low hf hw hx] at hs
  rw [integrand,← mul_assoc,residual]
  exact (mul_le_mul_of_nonpos_right
    (scaled_factor hn hf hw ha hh hl hx ((hh _ hx).trans hp.1)) (sub_nonpos.mpr hs)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hv hp' he hp.2) _)
      (mul_nonneg (sq_nonneg _) (factor_bounds hn hf hw hp' hx).1.le))

end TrialFlow

end PeriodicFronts
