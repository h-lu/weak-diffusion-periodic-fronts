module
public import Solutions.LongReach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic bounds for the displacement of the mass centre
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LongRange
open TrialFlow Stationary TraceCost RationalResponse EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem fifty : log 50 ≤ 4 := by
  have hv := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at hv
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [hv])

theorem log_linear (hx : 50 ≤ X) : log X ≤ 2/25*X := by
  have hp : 0 < X := by linarith only [hx]
  have ht := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 50))
  rw [log_div hp.ne' (by norm_num)] at ht
  linarith only [ht,fifty,hx]

theorem compare (hx : x ∈ levels) (hy : y ∈ levels)
    (hl : 50 ≤ distance x) (h : 1-y ≤ 50*distance x*(1-x)) :
    91/100*distance x ≤ distance y := by
  have hp : 0 < distance x := by linarith only [hl]
  have he := log_le_log (sub_pos.mpr hy.2) h
  rw [log_mul (by positivity) (sub_pos.mpr hx.2).ne',log_mul (by norm_num) hp.ne'] at he
  linarith only [he,(log_pair hx).2,(log_pair hy).1,hl,log_linear hl,fifty]

def testPoint (X : ℝ) := 1-1/(2*X)

theorem test_mem (hx : 50 ≤ X) : testPoint X ∈ levels := by
  have hp : 0 < X := by linarith only [hx]
  have hi : 1/(2*X) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hx]
  exact ⟨sub_nonneg.mpr hi,sub_lt_self _ (by positivity)⟩

theorem test_distance (hx : 50 ≤ X) : distance (testPoint X) ≤ 54/1000*X := by
  have hp : 0 < X := by linarith only [hx]
  have hz := test_mem hx
  have hl := log_le_log (add_pos_of_pos_of_nonneg one_pos hz.1)
    (show 1+testPoint X ≤ 2 by linarith only [hz.2])
  rw [Reset.distance_log hz,show 1-testPoint X = 1/(2*X) by unfold testPoint; ring,
    log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) hp.ne']
  linarith only [hl,log_linear hx,Real.log_two_lt_d9,hx]

end LongRange

end PeriodicFronts
