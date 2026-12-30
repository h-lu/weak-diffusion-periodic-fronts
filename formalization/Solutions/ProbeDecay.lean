module
public import Solutions.ProbeDrift
public import Solutions.ShiftedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The linear costs left by the physical tails and by the field input
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Attract
open scoped ENNReal
variable {d ε η ν k m M s t x y z u v a b c l r τ ρ H L V C δ T R K D γ κ : ℝ}
  {p q w : X d} {Y Φ : ℝ → X d} {U : Evolution d} {θ : ℕ → ℝ}

def shell (d ν x : ℝ) := exp (-ν*|x-d|)

theorem shell_pos (d ν x : ℝ) : 0 < shell d ν x := exp_pos _
theorem shell_le (hν : 0 ≤ ν) (d x : ℝ) : shell d ν x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (abs_nonneg _))

theorem shell_int (hν : 0 < ν) (d : ℝ) : Integrable (shell d ν) :=
  (exp_abs_integrable hν).comp_sub_right d

theorem farWeight_pos (d ν x : ℝ) : 0 < farWeight d ν x := exp_pos _

theorem cut_decay (hν : 0 ≤ ν) (d r x : ℝ) :
    farWeight d ν x * cut ν r (x-d) ≤ 2*exp (-r)*shell d ν x := by
  refine (mul_le_mul_of_nonneg_left (cut_le_exp hν r (x-d))
    (farWeight_pos d ν x).le).trans_eq ?_
  rw [farWeight,shell,mul_left_comm,mul_assoc 2,← exp_add,← exp_add]
  congr 2
  ring

theorem gate_decay (hν : 0 ≤ ν) (d r x : ℝ) :
    farWeight d ν x * gate (cut ν r (x-d)) ≤ 2*exp (-r) :=
  (mul_le_mul_of_nonneg_left (cut_gate _ _ _).2 (farWeight_pos _ _ _).le).trans
    ((cut_decay hν _ _ _).trans (mul_le_of_le_one_right (by positivity) (shell_le hν _ _)))

def input (E E₀ v z : ℝ) := 7*(E-E₀)*(1-2*v)*z

theorem input_le (hv : v ∈ Icc (0:ℝ) 1) (a b z : ℝ) :
    |input a b v z| ≤ 7*|a-b| * |z| := by
  rw [input,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (abs_le.mpr ⟨by linarith only [hv.2],by linarith only [hv.1]⟩)) (abs_nonneg _)

theorem input_cost (hν : 0 ≤ ν) (hv : v ∈ Icc (0:ℝ) 1)
    (hz : |z| ≤ K*farWeight d ν x) (hk : 0 < K) (a b r : ℝ) :
    cut ν r (x-d) * |input a b v z| ≤
      exp (-r)*(14*K*|a-b|)*shell d ν x := by
  refine (mul_le_mul_of_nonneg_left ((input_le hv a b z).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) (cut_pos _ _ _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cut_decay hν d r x)
    (show 0 ≤ 7*|a-b| * K by positivity)]

end Attract

end PeriodicFronts
