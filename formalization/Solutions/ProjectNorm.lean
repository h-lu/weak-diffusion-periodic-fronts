module
public import Solutions.ProjectDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exterior norm pays for the pressure deviation without endpoint loss
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace CutCost
open TrialFlow TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


theorem end_pair (hx : x ∈ Ico (f.z sLow) 1) (l : ℝ) :
    2*l*endGrad f w x ≤ l^2*(TrialFlow.trial d f w).outside x + 1/ratio d (f.z sLow) := by
  have hr := ratio_pos hn (hf.level low_band)
  have he := mul_le_mul_of_nonneg_left (outside_lower hn hf hw hx) (sq_nonneg l)
  refine le_trans ?_ (add_le_add he le_rfl)
  let u := endGrad f w x
  have hu : u^2 = (1-x)^2 * deriv (press f w) x ^ 2 := by
    unfold u endGrad
    rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,mul_div_cancel₀ _ hr.ne']
  have hs := sq_nonneg (l*ratio d (f.z sLow)*u-1)
  rw [sub_sq,mul_pow,hu] at hs
  change _*(2*l*u) ≤ _
  linarith only [hs]

theorem end_cost (hr : Regular f w) (l : ℝ) :
    2*l*(∫ x in Ico (f.z sLow) 1, endGrad f w x) ≤
      l^2*(TrialFlow.trial d f w).No^2 + (1-f.z sLow)/ratio d (f.z sLow) := by
  have hi := (outside_int hn hf hw hr).const_mul (l^2)
  have hj := integrableOn_const (μ := volume) (s := Ico (f.z sLow) 1)
    (C := 1/ratio d (f.z sLow)) measure_Ico_lt_top.ne
  have he := setIntegral_mono_on ((endGrad_int hn hf hr).const_mul (2*l))
    (hi.add hj) measurableSet_Ico (fun _ hx => end_pair hn hf hw hx l)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,← outside_square hn hf hw,
    setIntegral_const,volume_real_Ico,smul_eq_mul,max_eq_left (sub_nonneg.mpr
      (hf.level low_band).2.le),← mul_div_assoc,mul_one] at he
  exact he

theorem dist_norm (hr : Regular f w) :
    (∫ x in Ico (f.z sLow) 1, pressDist f w x) ≤
      √((1-f.z sLow)/ratio d (f.z sLow)) * (TrialFlow.trial d f w).No := by
  refine (deviation_L1 hn hf hw hr).trans ?_
  have hs := completing (sq_nonneg _) (end_cost hn hf hw hr)
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (No_nonneg _ _ _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hf.level low_band).2.le)
    (ratio_pos hn (hf.level low_band)).le),mul_comm]
  exact hs

end CutCost

end PeriodicFronts
