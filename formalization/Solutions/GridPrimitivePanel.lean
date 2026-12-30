module
public import Solutions.GridShellNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The clipped primitive on a single spatial panel
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}

def rampCost (i j k : ℕ) :=
  min (j-i) (upDiv (upMul (j-i) (base-downRate (i+j) 1 2)) k)

def contribution (k s t rate i j : ℕ) :=
  upMul (rampCost i j k) (upMul rate (response (radial s j) (radial t j)))

theorem ramp_bound (h : i ≤ j) (hj : j ≤ base) (hk : 0 < n) :
    min (val j-val i) ((val j-val i)*(1-(val i+val j)/2)/val n) ≤
      val (rampCost i j n) := by
  have hh : 0 ≤ 1-(val i+val j)/2 := by
    linarith only [mono h,(closed hj).2]
  have hv := low_rate (i+j) 1 2
  rw [add,Nat.cast_one,Nat.cast_ofNat,mul_one_div] at hv
  have he := sub_le base (downRate (i+j) 1 2)
  rw [one] at he
  have ht := (sub_le_sub_left hv 1).trans he
  rw [rampCost,min_eq]
  exact min_le_min (sub_le _ _) (div_high (pos hk)
    (mul_high hh (sub_le _ _) ht) le_rfl)

theorem contribution_bound (h : i ≤ j) (hj : j ≤ base) (hk : 0 < n)
    (s t rate : ℕ) :
    min (val j-val i) ((val j-val i)*(1-(val i+val j)/2)/val n) *
      (val rate * RationalResponse.factor (val (radial s j)) (val (radial t j))) ≤
        val (contribution n s t rate i j) :=
  mul_high (mul_nonneg (nn _) (RationalResponse.factor_pos (nn _) (nn _)).le)
    (ramp_bound h hj hk) (mul_high (RationalResponse.factor_pos (nn _) (nn _)).le
      le_rfl (response_up _ _))

end Grid

end PeriodicFronts
