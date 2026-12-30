module
public import Solutions.WidthBaseline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The automatic width data at each time of an occurring trajectory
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

open Radial Moving

theorem base_budget (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    Budget d (G t) w (basePrice d) (1/58) 4 (212/capLength d) 29 (8/5) (2/3) := by
  have hf := ho.1 t
  have hρ := (cap_spec hn).1
  have hk := hρ.1
  refine ⟨base_pos hn,by norm_num,by norm_num,by positivity,by norm_num,by norm_num,
    by norm_num,base_test hn hf hw,base_minorant hn hf hw,?_,?_,?_,by norm_num⟩
  · exact shrink (u := 5/4) (v := 13/20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact stretch (by norm_num) (by norm_num) (by norm_num)
  let u := (73/20-49/25*capLength d)/capLength d
  have hu : 0 ≤ u := div_nonneg (by linarith only [hρ.2]) hk.le
  have hh : 0 ≤ Sweep.reach (G t)-JointMass.tariff (G t) := by
    unfold JointMass.tariff
    linarith only [Sweep.reach_pos hf]
  have hz := (hf.level low_band).1
  have hm : u ≤ 2*(1+(G t).z sLow)*(u/2+
      basePrice d*(Sweep.reach (G t)-JointMass.tariff (G t))) := by
    linarith only [mul_nonneg hz hu,mul_nonneg (add_nonneg zero_le_one hz)
      (mul_nonneg (base_pos hn).le hh)]
  exact fun _ hy => linear_excess hn hw ho t (base_pos hn) hu (by positivity : 0 ≤ u/2)
    (base_decline hn) hm (base_coeff hn (cap_exterior hn hf)) hy

theorem raw_estimate (hn : Near d) (hw : Speed w) (ho : Occurs d G) (t : ℝ) :
    let ρ := capLength d
    let r := 1-(G t).z sLow
    8*(2-r)*tailNorm d (G t) w^2 ≤
      ρ*(2-r/2)*(113+39*ρ) + 2*ρ*(2-r)*r + (1+ρ)*r^2 := by
  have hk := (cap_spec hn).1.1
  have hi := Budget.capped hn (ho.1 t) hw (base_budget hn hw ho t)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hi ⊢
  rw [div_mul_cancel₀ _ hk.ne'] at hi
  refine hi.trans ?_
  apply add_le_add_left
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left
  · linarith only [hk]
  exact mul_nonneg hk.le (by linarith only [((ho.1 t).level low_band).1])

end WidthBound

end PeriodicFronts
