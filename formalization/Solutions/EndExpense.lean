module
public import Solutions.EndEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An explicit majorant with a rational primitive
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace EndGap
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def majorant (ρ k y : ℝ) := 4*k*ρ * (ρ^2*k/denominator ρ k y ^ 2)

theorem majorant_eq (ρ k y : ℝ) :
    majorant ρ k y = ρ * (2*k*ρ / denominator ρ k y)^2 := by
  rw [majorant]
  ring

theorem expense_le (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hg : gap d ≤ 1/2) (h : ∀ x ∈ levels, 1/5 ≤ press f w x)
    (hy : y ∈ Ico (f.z sLow) 1) :
    CutCost.expense d f w y ≤ majorant (capLength d) spread y := by
  have hc := (cap_spec hn).1.1
  have ht := denominator_pos hc spread_pos.le hy.2.le
  have he : CutCost.envelope d f w y ≤
      (2*spread*capLength d/denominator (capLength d) spread y) * (1-y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm (CutCost.envelope _ _ _ _)]
    exact envelope_control hn hf hw hg h hy
  rw [majorant_eq]
  exact (CutCost.expense_bound hn hf hw hy he).trans
    (div_le_self (mul_nonneg hc.le (sq_nonneg _)) (le_add_of_nonneg_right (hf.level low_band).1))

def profile (ρ k y : ℝ) := ρ^2 / denominator ρ k y

theorem profile_deriv (hc : 0 < ρ) (hk : 0 ≤ k) (hy : y ≤ 1) :
    HasDerivAt (profile ρ k) (ρ^2*k/denominator ρ k y ^ 2) y := by
  have h : HasDerivAt (denominator ρ k) (-k) y := by
    refine ((((hasDerivAt_id' y).const_sub 1).const_mul k).const_add (ρ^2)).congr_deriv ?_
    ring
  refine ((hasDerivAt_const _ (ρ^2)).fun_div h
    (denominator_pos hc hk hy).ne').congr_deriv ?_
  ring

theorem majorant_cont (hc : 0 < ρ) (hk : 0 ≤ k) :
    ContinuousOn (majorant ρ k) (Icc z 1) := by
  have he : Continuous (denominator ρ k) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id'))
  exact continuousOn_const.mul (continuousOn_const.div (he.continuousOn.pow 2)
    (fun y hy => (sq_pos_of_pos (denominator_pos hc hk hy.2)).ne'))

end EndGap

end PeriodicFronts
