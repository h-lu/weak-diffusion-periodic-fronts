module
public import Solutions.ResponseSliceAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The quadratic moment of the clipped spatial weight
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound CutCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def moment (l m v : ℝ) := m*(1-l/2) + v*(1/3-l/2+l^2/3-l^3/12)

theorem integral_square (hl : l ∈ Ioc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, cutWeight l x * x^2) = 1/3-l/2+l^2/3-l^3/12 := by
  have hi : Continuous (fun x => cutWeight l x * x^2) := (cutWeight_cont _).mul (by fun_prop)
  have h₁ : EqOn (fun x => cutWeight l x * x^2) (fun x => x^2) (uIcc 0 (1-l)) := by
    rw [uIcc_of_le (sub_nonneg.mpr hl.2)]
    intro x hx
    dsimp only
    rw [cut_left hl.1 hx.2,one_mul]
  have h₂ : EqOn (fun x => cutWeight l x * x^2) (fun x => (x^2-x^3)/l) (uIcc (1-l) 1) := by
    rw [uIcc_of_le (sub_le_self _ hl.1.le)]
    intro x hx
    dsimp only
    rw [cut_right hl.1 hx.1]
    ring
  have hp := hl.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 (1-l))
      (hi.intervalIntegrable _ _),intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_div,intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x^3) by fun_prop).intervalIntegrable _ _),
    integral_pow,integral_pow,integral_pow]
  norm_num
  field_simp
  ring

theorem evaluate (hl : l ∈ Ioc (0:ℝ) 1) (m v : ℝ) :
    (∫ x in Ico (0:ℝ) 1, cutWeight l x*(m+v*x^2)) = moment l m v := by
  have hi : Continuous (fun x => cutWeight l x * x^2) := (cutWeight_cont _).mul (by fun_prop)
  have he (x : ℝ) : cutWeight l x*(m+v*x^2) = m*cutWeight l x + v*(cutWeight l x*x^2) := by ring
  simp_rw [he]
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (((cutWeight_cont l).intervalIntegrable _ _).const_mul _)
      ((hi.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_square hl,← CutCost.portion, CutCost.total hl]
  rfl

end ResponseChord

end PeriodicFronts
