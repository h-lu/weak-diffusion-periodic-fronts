module
public import Solutions.WidthOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A comparison with a centered affine error of zero integral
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

theorem centered (hy : 0 < y) (hy' : y ≤ r) (hr : r ≤ 1) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (he : 4*(2-y)*p ≤ ρ*H+2*ρ+y)
    (hm : y*H ≤ r/2*H+(y-r/2)*V) :
    8*(2-r)*p ≤ ρ*(2-r/2)*H+2*ρ*(2-r)+2*(1+ρ)*y + ρ*V*(y-r/2) := by
  have hp : 0 < 2-y := by linarith only [hr,hy']
  have hh : (2-r+y)*(ρ*H+2*ρ+y) ≤
      ρ*(2-r/2)*H+2*ρ*(2-r)+2*(1+ρ)*y + ρ*V*(y-r/2) := by
    linarith only [mul_le_mul_of_nonneg_left hm hρ,mul_nonneg hy.le (sub_nonneg.mpr hy')]
  refine le_trans ?_ hh
  apply le_of_mul_le_mul_left _ hp
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ 2-r by linarith only [hr])
  have hb := mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hy'))
    (show 0 ≤ ρ*H+2*ρ+y by positivity)
  linarith only [ha,hb]

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw

variable (h : Budget d f w p m c a b s t)
include h

theorem Budget.centered_bound (hy : y ∈ Ico (f.z sLow) 1) :
    let ρ := capLength d
    let r := 1-f.z sLow
    let F := major ρ a b s t
    8*(2-r)*CutCost.expense d f w y ≤
      ρ*(2-r/2)*F (1-y)+2*ρ*(2-r)+2*(1+ρ)*(1-y)+ρ*F (r/2)*((1-y)-r/2) := by
  have hr := (cap_spec hn).1.1.le
  have hz := hf.level low_band
  have hv := sub_pos.mpr hy.2
  have hu := major_anti hr h.large h.small h.negSlope h.posSlope
  exact centered hv (sub_le_sub_left hy.1 1) (sub_le_self _ hz.1) hr
    (major_nonneg _ _ _ _ _ _) (by
      rw [show (2:ℝ)-(1-y) = 1+y by ring]
      exact Budget.expense hn hf hw h hy)
    (mid_correction hu hv (sub_pos.mpr hz.2))

end WidthBound

end PeriodicFronts
