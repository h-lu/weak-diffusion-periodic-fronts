module
public import Solutions.HighPressureFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Affine tests for the pressure scales
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace HighZone
open TrialFlow Stationary EndGap TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

theorem tangent (n : ℕ) (hs : 0 < s) :
    log (101/50*s) ≤ (n+1:ℝ)*(694/1000)+1/100+s/2^n-1 := by
  have ha := log_le_sub_one_of_pos (show 0 < s/2^n by positivity)
  rw [log_div hs.ne' (by positivity),log_pow] at ha
  have hx := log_le_sub_one_of_pos (show (0:ℝ) < 101/100 by norm_num)
  rw [show 101/50*s = 101/100*(2*s) by ring,log_mul (by norm_num) (by positivity),
    log_mul two_pos.ne' hs.ne']
  linarith only [ha,hx,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem threshold (n : ℕ) (hs : 8 ≤ s) (hu : s ≤ 29/10*X)
    (hv : 169/500*s + (n+1:ℝ)*(694/1000)+s/2^n ≤ X+49/100) : Threshold X s := by
  refine ⟨hs,hu,?_⟩
  linarith only [hv,tangent n (by linarith only [hs] : 0 < s)]

theorem eight (hx : 6 ≤ X) : Threshold X 8 := by
  exact threshold 3 le_rfl (by linarith only [hx]) (by norm_num; linarith only [hx])

theorem below_line (hx : 6 ≤ X) :
    169/500*(19/10*X) + (log (261/125*(19/10*X))+1)/2 ≤ X := by
  have hp : 0 < X := by linarith only [hx]
  have hh := log_le_sub_one_of_pos (show 0 < 261/125*(19/10*X)/2^4 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,Real.log_two_lt_d9,hx]

end HighZone

end PeriodicFronts
