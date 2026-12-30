module
public import Solutions.MixPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Smooth absolute values and their first derivative
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Kato
variable {D : ℝ → ℝ} {e : ℝ}

def soft (e x : ℝ) := √(x^2+e^2)
def sign (e x : ℝ) := x / soft e x
def H (e : ℝ) (f : ℝ → ℝ) (x : ℝ) := soft e (f x)

theorem soft_cont (e : ℝ) : Continuous (soft e) :=
  ((continuous_id'.pow 2).add continuous_const).sqrt

theorem soft_sq (e x : ℝ) : soft e x^2 = x^2+e^2 := Real.sq_sqrt (by positivity)

theorem soft_pos (he : 0 < e) (x : ℝ) : 0 < soft e x :=
  Real.sqrt_pos.mpr (by positivity)

theorem soft_abs (e x : ℝ) : |x| ≤ soft e x := by
  rw [soft,← Real.sqrt_sq_eq_abs x]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem soft_lower (he : 0 < e) (x : ℝ) : e ≤ soft e x := by
  exact (Real.sqrt_sq he.le).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x)))

theorem soft_upper (he : 0 < e) (x : ℝ) : soft e x ≤ |x| + e := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [sq_abs x,mul_nonneg (abs_nonneg x) he.le]

theorem sign_cont (he : 0 < e) : Continuous (sign e) :=
  continuous_id'.div (soft_cont e) (fun x => (soft_pos he x).ne')

theorem sign_le (he : 0 < e) (x : ℝ) : |sign e x| ≤ 1 := by
  rw [sign,abs_div,abs_of_pos (soft_pos he x),div_le_one (soft_pos he x)]
  exact soft_abs e x

theorem defect (he : 0 < e) (x : ℝ) : |sign e x*x-soft e x| ≤ e := by
  have hp := soft_pos he x
  have hh : sign e x*x-soft e x = -(e^2/soft e x) := by
    unfold sign
    field_simp
    linarith only [soft_sq e x]
  rw [hh,abs_neg,abs_of_nonneg (by positivity : 0 ≤ e^2/soft e x),div_le_iff₀ hp,sq]
  exact mul_le_mul_of_nonneg_left (soft_lower he x) he.le

theorem soft_deriv (he : 0 < e) (hf : HasDerivAt f p x) :
    HasDerivAt (H e f) (sign e (f x)*p) x := by
  have hh : 0 < f x^2+e^2 := by positivity
  refine (((hf.pow 2).add_const (e^2)).sqrt hh.ne').congr_deriv ?_
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  unfold sign soft
  have hu := Real.sqrt_pos.mpr hh
  field_simp

theorem H_smooth (he : 0 < e) (hf : Smooth f) : Smooth (H e f) :=
  ((hf.pow 2).add contDiffOn_const).sqrt (fun y _ =>
    (show 0 < f y^2+e^2 by positivity).ne')

end Kato

end Mix

end PeriodicFronts
