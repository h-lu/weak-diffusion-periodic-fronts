module
public import Solutions.JointSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The weighted exterior derivative estimate and a squared obstruction
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace JointMass
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w) (hr : Regular f w)
  (hc : ∀ y ∈ Ico (f.z sLow) 1, density f y ≤ C)
include hn hf hw

theorem pair (hx : x ∈ Ico (f.z sLow) 1) (l : ℝ) :
    2*l*pull f w x ≤ l^2*(TrialFlow.trial d f w).outside x +
      average f x ^ 2 / ratio d (f.z sLow) := by
  have hr' := ratio_pos hn (hf.level low_band)
  have he := mul_le_mul_of_nonneg_left (outside_lower hn hf hw hx) (sq_nonneg l)
  refine le_trans ?_ (add_le_add he le_rfl)
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_add,mul_div_cancel₀ _ hr'.ne']
  have hv : pull f w x = average f x * ((1-x)*|deriv (press f w) x|) := by
    rw [average,pull,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne']
  have hu := sq_nonneg (l*ratio d (f.z sLow)*((1-x)*|deriv (press f w) x|) - average f x)
  rw [sub_sq,mul_pow,mul_pow (1-x),sq_abs] at hu
  rw [hv]
  linarith only [hu]

include hr hc

theorem pull_sq :
    (∫ x in Ico (f.z sLow) 1, pull f w x)^2 ≤
      (TrialFlow.trial d f w).No^2 * (budget f C / ratio d (f.z sLow)) := by
  refine TraceCost.completing (sq_nonneg _) (fun l => ?_)
  have hi := (outside_int hn hf hw hr).const_mul (l^2)
  have hj := (average_sq_int hn hf hc).div_const (ratio d (f.z sLow))
  have he := setIntegral_mono_on ((pull_int hn hf hr hc).const_mul (2*l))
    (hi.add hj) measurableSet_Ico (fun _ hx => pair hn hf hw hx l)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_div,
    ← outside_square hn hf hw] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (average_sq hn hf hc) (ratio_pos hn (hf.level low_band)).le))

theorem total_sq (hne : project d f w ≠ center d f w) :
    ratio d (f.z sLow) * total d f w ^ 2 ≤
      4 * budget f C * (TrialFlow.trial d f w).No^2 := by
  have hh : 0 ≤ total d f w :=
    add_nonneg (cost_nonneg hn hf hw) (mul_nonneg hn.1.le (abs_nonneg _))
  have hu := pow_le_pow_left₀ hh (total_pull hn hf hw hr hc hne) 2
  have hq := ratio_pos hn (hf.level low_band)
  have hp := pull_sq hn hf hw hr hc
  rw [← mul_div_assoc,le_div_iff₀ hq] at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hu hq.le]

end JointMass

end PeriodicFronts
