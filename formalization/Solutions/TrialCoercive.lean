module
public import Solutions.TrialKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A global lower slope for the mass map and stability of both uncapped roots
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


theorem trim (r a b : ℝ) : |min r a - min r b| ≤ |a-b| := by
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] using
    abs_min_sub_min_le_max r a r b

theorem strip_bridge (hx : x ∈ strip) (hy : y ∈ strip) : uIcc x y ⊆ strip :=
  ordConnected_Ico.uIcc_subset hx hy

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem inv_parameter (hp : 0 < p) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) : inverse f w b p ≤ inverse f w a p := by
  obtain ⟨h₁,h₂⟩ := solve hf hw ha hp
  obtain ⟨h₃,h₄⟩ := solve hf hw hb hp
  apply ((mean_anti hf hw ha.1).le_iff_ge h₁ h₃).mp
  refine h₂.trans_le (h₄.symm.trans_le ?_)
  exact avg_le hf hw (recip_cont hf hb.1 h₃) (recip_cont hf ha.1 h₃) fun _ hs =>
    one_div_le_one_div_of_le (denom_pos hf ha.1 h₃ hs)
      (add_le_add_right (mul_le_mul_of_nonneg_right hab (disp_nonneg hf hs)) _)

theorem inv_one (hp : 0 < p) : 0 < inverse f w 1 p :=
  (solve hf hw (right_mem_Icc.mpr zero_le_one) hp).1

theorem shell_floor (hp : 0 < p) (hx : x ∈ strip) : inverse f w 1 p ≤ shell f w p x := by
  have hy := B_closed (strip_reflect hx)
  apply (inv_parameter hf hw hp hy (right_mem_Icc.mpr zero_le_one) hy.2).trans
  rw [shell,le_div_iff₀ (sub_pos.mpr hx.2),mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hx.1) (solve hf hw hy hp).1.le

theorem mass_lower (hp : 0 < p) (hx : x ∈ strip) (hy : y ∈ strip) (h : x ≤ y) :
    (y-x)*inverse f w 1 p ≤ mass f w p y - mass f w p x := by
  have h₁ := ((shell_cont hf hw hp).mono (strip_bridge strip_zero hx)).intervalIntegrable
    (μ := volume)
  have h₂ := ((shell_cont hf hw hp).mono (strip_bridge hx hy)).intervalIntegrable (μ := volume)
  have ha := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have h₃ := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := inverse f w 1 p))
    h₂ (fun _ hh => shell_floor hf hw hp (within_strip hy ⟨hx.1.trans hh.1,hh.2⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₃
  rw [mass,mass,← ha,add_sub_cancel_left]
  exact h₃

theorem mass_control (hp : 0 < p) (hx : x ∈ strip) (hy : y ∈ strip) :
    |x-y| * inverse f w 1 p ≤ |mass f w p x - mass f w p y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact (mass_lower hf hw hp hx hy h).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (mass_lower hf hw hp hy hx h).trans (le_abs_self _)

theorem length_control (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    |lengthAt f w p x-lengthAt f w p y| * inverse f w 1 p ≤ |x-y| := by
  have hh := mass_control hf hw hp (length_mem hf hw hp hx) (length_mem hf hw hp hy)
  rwa [(solve_mass hf hw hp hx).2,(solve_mass hf hw hp hy).2] at hh

end TrialFlow

end PeriodicFronts
