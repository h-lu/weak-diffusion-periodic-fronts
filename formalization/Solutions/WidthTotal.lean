module
public import Solutions.WidthIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integrated estimate with freely chosen rational cost bounds
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace WidthBound
open TrialFlow ShellBound FixedTail CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem total_scaled (hρ : 0 < ρ) (ha : 0 < a) (hs : 0 ≤ s) (hm : 0 < m)
    (hr : 0 < r) (he : s*m ≤ 1) :
    total a (s*a/ρ) (m*ρ) r ≤ (2*m-s*m^2)*(a*ρ) := by
  have hh : s*a/ρ*(m*ρ) ≤ a := by
    field_simp
    linarith only [he]
  refine (total_cap ha (by positivity) (mul_pos hm hρ) hr hh).trans_eq ?_
  field_simp

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.estimate
    (hu : total a (s*a/capLength d) (77/200*capLength d) (1-f.z sLow) ≤ u)
    (hv : total b (t*b/capLength d) (capLength d) (1-f.z sLow) ≤ v) :
    let ρ := capLength d
    let r := 1-f.z sLow
    8*(2-r)*tailNorm d f w^2 ≤ ρ*(2-r/2)*(u+v) + 2*ρ*(2-r)*r + (1+ρ)*r^2 := by
  refine (Budget.norm_sum hn hf hw h).trans ?_
  apply add_le_add_left
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_left (add_le_add hu hv) (mul_nonneg (cap_spec hn).1.1.le
    (by linarith only [(hf.level low_band).1]))

theorem Budget.capped (ha : 0 < a) (hb : 0 < b) (hs : s*(77/200) ≤ 1) (ht : t ≤ 1) :
    let ρ := capLength d
    let r := 1-f.z sLow
    let u := (2*(77/200)-s*(77/200)^2)*(a*ρ)
    let v := (2-t)*(b*ρ)
    8*(2-r)*tailNorm d f w^2 ≤ ρ*(2-r/2)*(u+v) + 2*ρ*(2-r)*r + (1+ρ)*r^2 := by
  have hr := sub_pos.mpr (hf.level low_band).2
  have hρ := (cap_spec hn).1.1
  have hu := total_scaled hρ ha h.negSlope (by norm_num : (0:ℝ) < 77/200) hr hs
  have hv := total_scaled hρ hb h.posSlope one_pos hr (by simpa only [mul_one] using ht)
  simp only [one_mul,mul_one,one_pow] at hv
  exact Budget.estimate hn hf hw h hu hv

end WidthBound

end PeriodicFronts
