module
public import Solutions.WidthTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Global constants for the uniform comparison pressure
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

theorem mass_linear (hn : Near d) : gap d * (2-capLength d) ≤
    Observation.ratio * capLength d := by
  have hr := (cap_spec hn).1
  have hk := (show (0:ℝ) < 1792651/1000000 by norm_num).trans Observation.ratio_bounds.1
  apply le_of_mul_le_mul_right _ (show 0 < 2-capLength d by linarith only [hr.2])
  linarith only [Observation.gap_ratio hn,
    mul_nonneg (mul_nonneg hk.le hr.1.le) (sub_nonneg.mpr hr.2.le)]

theorem base_linear (hn : Near d) :
    (basePrice d*Ceiling.scaled d-1)*capLength d ≤ 73/20-49/25*capLength d := by
  rw [sub_mul,one_mul,mul_right_comm,base_identity hn,Observation.ceiling hn]
  linarith only [mass_linear hn,Observation.ratio_bounds.2]

theorem base_decline (hn : Near d) :
    basePrice d*Ceiling.scaled d-1 ≤ (73/20-49/25*capLength d)/capLength d :=
  (le_div_iff₀ (cap_spec hn).1.1).mpr (base_linear hn)

theorem base_coeff (hn : Near d) (hr : r ≤ capLength d) :
    let u := (73/20-49/25*capLength d)/capLength d
    u + (u/2)*r ≤ 1/58*(212/capLength d) := by
  have hs := (cap_spec hn).1
  have hd := hs.1
  have ht : 0 ≤ 73/20-49/25*capLength d := by linarith only [hs.2]
  dsimp only
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr ht,hs.1,sq_nonneg (capLength d)]

end WidthBound

end PeriodicFronts
