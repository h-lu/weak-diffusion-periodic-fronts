module
public import Solutions.ScaledTailVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A radius-independent comparison pressure for the cap mass
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ScaledTail
open TrialFlow Stationary MassDistance EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem cap_mass (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hq : 0 < q) (hs : 0 < s) (hs' : s ≤ q*Sweep.reach f)
    (he : capLength d ≤ r) (hr : r ≤ 1)
    (hd : MassDistance.base r/r ≤ q*Observation.ratio/(2-capLength d)^2 +
      saving s (capLength d)) :
    mass f w (q/capLength d) (capLength d) ≤ gap d := by
  have hp := (cap_spec hn).1.1
  have ht := cap_mem hn
  have hi : s/capLength d ≤ q/capLength d*Sweep.reach f := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs' hp.le
  apply le_of_mul_le_mul_left _ (div_pos hq hp)
  refine (MassDistance.outer_ceiling hf hw (div_pos hs hp) hi ht ht le_rfl).trans ?_
  rw [cap_identity hn]
  exact (volume hp he hr _).trans (mul_le_mul_of_nonneg_left
    (by linarith only [hd]) hp.le)

theorem exp_check (hm : 0 < m) (he : x ≤ log (525/(548*m))) :
    ShellBound.factor*m*exp x ≤ 1 := by
  have hp := mul_pos (show (0:ℝ) < 548 by norm_num) hm
  have hi := (exp_le_exp.mpr he).trans_eq (exp_log (div_pos (by norm_num) hp))
  unfold ShellBound.factor
  linarith only [(le_div_iff₀ hp).mp hi]

theorem cap_price (hn : Near d) (q : ℝ) :
    q/capLength d*capLength d = q :=
  div_mul_cancel₀ _ (cap_spec hn).1.1.ne'

end ScaledTail

end PeriodicFronts
