module
public import Solutions.DisplaceTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mass increments and their pressure multiples are antitone in pressure
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace FixedTail
open TrialFlow EndGap CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hf : f.Valid d) (hw : Speed w)
include hf hw

theorem scaled_shell (hx : x ∈ Icc (0:ℝ) 1) (hp : 0 < p) (h : p ≤ q) :
    q * shell f w q x ≤ p * shell f w p x := by
  rcases hx.1.eq_or_lt with he|hh
  · rw [← he,shell_zero hf hw hp,shell_zero hf hw (hp.trans_le h),
      mul_one_div_cancel hp.ne',mul_one_div_cancel (hp.trans_le h).ne']
  have hv := short_level (show x ∈ Ioc (0:ℝ) 1 from ⟨hh,hx.2⟩)
  rw [shell_eq _ _ _ ⟨hh,(short_strip hx).2⟩,shell_eq _ _ _ ⟨hh,(short_strip hx).2⟩]
  linarith only [mul_le_mul_of_nonneg_left (CutCost.scaled_anti hf hw hv hp h) hh.le]

theorem mass_diff (hp : 0 < p) (ha : a ∈ strip) (hb : b ∈ strip) :
    mass f w p b - mass f w p a = ∫ x in a..b, shell f w p x := by
  have hi := ((shell_cont hf hw hp).mono (strip_bridge strip_zero ha)).intervalIntegrable
    (μ := volume)
  have hj := ((shell_cont hf hw hp).mono (strip_bridge ha hb)).intervalIntegrable
    (μ := volume)
  rw [mass,mass,← intervalIntegral.integral_add_adjacent_intervals hi hj,add_sub_cancel_left]

theorem increment_anti (hp : 0 < p) (h : p ≤ q) (ha : a ∈ strip) (hb : b ∈ strip)
    (hab : a ≤ b) :
    mass f w q b - mass f w q a ≤ mass f w p b - mass f w p a := by
  have hq := hp.trans_le h
  have hi := strip_bridge ha hb
  rw [mass_diff hf hw hp ha hb,mass_diff hf hw hq ha hb]
  apply intervalIntegral.integral_mono_on hab ((shell_cont hf hw hq).mono hi).intervalIntegrable
    ((shell_cont hf hw hp).mono hi).intervalIntegrable
  rw [uIcc_of_le hab] at hi
  exact fun _ hx => (shell_anti hf hw (hi hx)).antitoneOn hp hq h

theorem scaled_increment_anti (hp : 0 < p) (h : p ≤ q) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) :
    q * (mass f w q b - mass f w q a) ≤ p * (mass f w p b - mass f w p a) := by
  have hq := hp.trans_le h
  have hu := short_strip (show a ∈ Icc (0:ℝ) 1 from ⟨ha,hab.trans hb⟩)
  have hv := short_strip (show b ∈ Icc (0:ℝ) 1 from ⟨ha.trans hab,hb⟩)
  have hi := strip_bridge hu hv
  rw [mass_diff hf hw hp hu hv,mass_diff hf hw hq hu hv,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    (((shell_cont hf hw hq).mono hi).intervalIntegrable.const_mul _)
    (((shell_cont hf hw hp).mono hi).intervalIntegrable.const_mul _)
    (fun _ hx => scaled_shell hf hw ⟨ha.trans hx.1,hx.2.trans hb⟩ hp h)

end FixedTail

end PeriodicFronts
