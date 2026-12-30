module
public import Solutions.JointPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A sharp square bound from the mass and pointwise density ceiling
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

def budget (f : Shape) (C : ℝ) :=
  2*C*tail f (f.z sLow) - potential f (f.z sLow)

variable (hn : Near d) (hf : f.Valid d)
  (hc : ∀ y ∈ Ico (f.z sLow) 1, density f y ≤ C)
include hn hf hc

theorem product_int :
    IntegrableOn (fun x => 2*density f x * average f x) (Ico (f.z sLow) 1) := by
  have hu := (density_cont hf).mono (show Ico (f.z sLow) 1 ⊆ levels from
    Ico_subset_Ico_left (hf.level low_band).1)
  refine bounded_int (C := 2*C*C)
    ((continuousOn_const.mul hu).mul (average_cont hn hf)) (fun x hx => ?_)
  have ha := average_bounds hf hc hx
  have hd := density_pos hf (outer_mem hf hx)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le hd.le) ha.1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc _ hx) two_pos.le) ha.2 ha.1
    (mul_nonneg two_pos.le (hd.le.trans (hc _ hx)))

theorem potential_diff :
    (∫ x in Ico (f.z sLow) 1, rate f x) = -potential f (f.z sLow) := by
  have hz := hf.level low_band
  have hi : IntegrableOn (rate f) (Ico (f.z sLow) 1) :=
    (average_sq_int hn hf hc).sub (product_int hn hf hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.2
    (fun _ hx => potential_deriv hf ⟨hz.1.trans_lt hx.1,hx.2⟩)
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hz.2.le).mpr hi)
    (potential_left hn hf) (potential_right hf hc)
  rwa [intervalIntegral.integral_of_le hz.2.le,← integral_Ico_eq_integral_Ioc,zero_sub] at he

theorem average_sq :
    (∫ x in Ico (f.z sLow) 1, average f x ^ 2) ≤ budget f C := by
  have hz := hf.level low_band
  have hi := (density_int hf).mono_set (Ico_subset_Ico_left hz.1)
  have he := setIntegral_mono_on (product_int hn hf hc) (hi.const_mul (2*C)) measurableSet_Ico
    (fun x hx => by
      rw [mul_right_comm,mul_assoc,mul_assoc (2:ℝ) C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (average_bounds hf hc hx).2 (density_pos hf (outer_mem hf hx)).le)
        two_pos.le)
  rw [integral_const_mul,← tail_eq hf hz] at he
  have hj := potential_diff hn hf hc
  rw [show rate f = fun x => average f x ^ 2 - 2 * density f x * average f x from rfl,
    integral_sub (average_sq_int hn hf hc) (product_int hn hf hc)] at hj
  unfold budget
  linarith only [he,hj]

omit hn hc in
theorem budget_identity (C : ℝ) :
    budget f C = C^2 * (1-f.z sLow) -
      (C*(1-f.z sLow) - tail f (f.z sLow))^2/(1-f.z sLow) := by
  have hz := sub_pos.mpr (hf.level low_band).2
  rw [budget,potential]
  field_simp
  ring

end JointMass

end PeriodicFronts
