module
public import Solutions.EndShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform comparison of mass increments up to the cap
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem scaled_mass_upper (hp : 0 < p) (hx : x ∈ Icc (0:ℝ) 1) :
    p * mass f w p x ≤ 2*x := by
  have hi := (trial_bound hf hw hp le_rfl
    (show 1-x ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)).2
  rw [sub_sub_cancel] at hi
  have hu := mul_le_mul_of_nonneg_left hi hp.le
  rw [← mul_assoc (2:ℝ),mul_comm p (2*x*(1/p)),mul_assoc,one_div_mul_cancel hp.ne',mul_one] at hu
  exact hu

include hn

theorem increment (hp : 0 < p) (ha : 0 ≤ a) (hb : b ≤ capLength d) (hab : a ≤ b)
    (ht : p*b*8 ≤ t) : b-a ≤ multiplier t * p * (mass f w p b - mass f w p a) := by
  have hh := hb.trans (cap_spec hn).1.2.le
  have h₁ := short_strip (show a ∈ Icc (0:ℝ) 1 from ⟨ha,hab.trans hh⟩)
  have h₂ := short_strip (show b ∈ Icc (0:ℝ) 1 from ⟨ha.trans hab,hh⟩)
  have hi := ((shell_cont hf hw hp).mono (strip_bridge strip_zero h₁)).intervalIntegrable
    (μ := volume)
  have hj := ((shell_cont hf hw hp).mono (strip_bridge h₁ h₂)).intervalIntegrable
    (μ := volume)
  have he := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := (1:ℝ)))
    (hj.const_mul (multiplier t*p)) (fun x hx =>
      shell_floor hn hf hw hp ⟨ha.trans hx.1,hx.2.trans hh⟩
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hp.le)
          (by norm_num : (0:ℝ) ≤ 8)).trans ht))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul] at he
  rw [mass,mass,← intervalIntegral.integral_add_adjacent_intervals hi hj,add_sub_cancel_left]
  exact he

theorem step (hp : 0 < p) (ha : 0 ≤ a) (hb : b ≤ capLength d) (hab : a ≤ b)
    (hk : p * capLength d ≤ 8) :
    b-a ≤ multiplier 64 * p * (mass f w p b - mass f w p a) :=
  increment hn hf hw hp ha hb hab
    (by linarith only [(mul_le_mul_of_nonneg_left hb hp.le).trans hk])

theorem length_le (hp : 0 < p) (hx : x ∈ Icc 0 (capLength d))
    (hk : p * capLength d ≤ 8) :
    x ≤ multiplier 64 * p * mass f w p x := by
  simpa only [mass_zero,sub_zero] using step hn hf hw hp le_rfl hx.2 hx.1 hk

end EndGap

end PeriodicFronts
