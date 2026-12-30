module
public import Solutions.TransportLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The exact second derivative of the smoothed absolute value along a spatial line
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

namespace Transport
open Mix.Kato
variable {h β j W P : ST} {e : ℝ}

theorem sign_deriv {f : ℝ → ℝ} (he : 0 < e) (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => Mix.Kato.sign e (f z))
      (v*e^2/soft e (f x)^3) x := by
  have hp := soft_pos he (f x)
  refine (hf.fun_div (soft_deriv he hf) hp.ne').congr_deriv ?_
  unfold Mix.Kato.H Mix.Kato.sign
  field_simp
  linarith only [congrArg (fun z => v*z) (soft_sq e (f x))]

def first (e : ℝ) (h : ST) : ST := fun t x =>
  Mix.Kato.sign e (h t x) * spatialD h t x

def second (e : ℝ) (h : ST) : ST := fun t x =>
  spatialD h t x * e^2 / soft e (h t x)^3 * spatialD h t x +
    Mix.Kato.sign e (h t x) * spatialD (spatialD h) t x

theorem first_at (hh : SpatialRegular h) (he : 0 < e) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (Mix.Kato.H e (h t)) (first e h t x) x :=
  soft_deriv he (hh.dx t ht x)

theorem second_at (hh : SpatialRegular h) (he : 0 < e) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (first e h t) (second e h t x) x :=
  (sign_deriv he (hh.dx t ht x)).fun_mul (hh.dxx t ht x)

theorem second_ge (he : 0 < e) (h : ST) (t x : ℝ) :
    Mix.Kato.sign e (h t x) * spatialD (spatialD h) t x ≤ second e h t x := by
  unfold second
  apply le_add_of_nonneg_left
  rw [div_mul_eq_mul_div,mul_right_comm,← sq]
  exact div_nonneg (by positivity) (pow_nonneg (soft_pos he _).le _)

theorem first_bound (he : 0 < e) (h : ST) (t x : ℝ) :
    |first e h t x| ≤ |spatialD h t x| :=
  Mix.abs_unit_mul (sign_le he _) le_rfl

end Transport

end Attract

end PeriodicFronts
