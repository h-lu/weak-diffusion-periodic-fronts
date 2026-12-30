module
public import Solutions.MixEnergyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The quadratic energy, its square root and a linear bound for the source
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mix
variable {α β γ k K l r t s u x y z p q a₀ a₁ a₂ b c C M L N U δ ε T : ℝ}
  {g f h v : ℝ → ℝ} {a G j : ST} {cuts : Finset ℝ}

namespace Scales
variable (D : Scales k K)

def E (g : ℝ → ℝ) (x : ℝ) :=
  D.L*shapePotential g x^2 + D.N*anchored g x^2 + density g x^2

def amp (g : ℝ → ℝ) (x : ℝ) := √(D.E g x)

def linearSize (g : ℝ → ℝ) (x : ℝ) :=
  D.L*|shapePotential g x| + D.N*|anchored g x| + |density g x|

theorem E_ge (g : ℝ → ℝ) (x : ℝ) :
    shapePotential g x^2 + anchored g x^2 + density g x^2 ≤ D.E g x :=
  add_le_add_left (add_le_add (le_mul_of_one_le_left (sq_nonneg _) D.first)
    (le_mul_of_one_le_left (sq_nonneg _) D.second)) _

theorem E_nonneg (g : ℝ → ℝ) (x : ℝ) : 0 ≤ D.E g x := by
  exact le_trans (by positivity) (D.E_ge g x)

theorem amp_nonneg (g : ℝ → ℝ) (x : ℝ) : 0 ≤ D.amp g x := Real.sqrt_nonneg _

theorem amp_sq (g : ℝ → ℝ) (x : ℝ) : D.amp g x^2 = D.E g x := Real.sq_sqrt (D.E_nonneg g x)

theorem abs_h (g : ℝ → ℝ) (x : ℝ) : |shapePotential g x| ≤ D.amp g x := by
  rw [amp,← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_trans ?_ (D.E_ge g x))
  linarith only [sq_nonneg (anchored g x),sq_nonneg (density g x)]

theorem abs_F (g : ℝ → ℝ) (x : ℝ) : |anchored g x| ≤ D.amp g x := by
  rw [amp,← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_trans ?_ (D.E_ge g x))
  linarith only [sq_nonneg (shapePotential g x),sq_nonneg (density g x)]

theorem abs_Q (g : ℝ → ℝ) (x : ℝ) : |density g x| ≤ D.amp g x := by
  rw [amp,← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_trans ?_ (D.E_ge g x))
  linarith only [sq_nonneg (shapePotential g x),sq_nonneg (anchored g x)]

def pairing (g f : ℝ → ℝ) (x : ℝ) :=
  D.L*shapePotential g x*shapePotential f x + D.N*anchored g x*anchored f x +
    density g x*density f x

theorem pairing_le (f g : ℝ → ℝ) (x : ℝ) :
    D.pairing g f x ≤ D.amp g x * D.linearSize f x := by
  have hi {a b : ℝ} (ha : |a| ≤ D.amp g x) : a*b ≤ D.amp g x*|b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  unfold pairing linearSize
  linarith only [mul_le_mul_of_nonneg_left (hi (b := shapePotential f x) (D.abs_h g x)) D.L_pos.le,
    mul_le_mul_of_nonneg_left (hi (b := anchored f x) (D.abs_F g x)) D.N_pos.le,
    hi (b := density f x) (D.abs_Q g x)]

theorem amp_le (g : ℝ → ℝ) (x : ℝ) : D.amp g x ≤ D.linearSize g x := by
  rcases (D.amp_nonneg g x).eq_or_lt with h|h
  · rw [← h,linearSize]
    have hl := D.L_pos
    have hn := D.N_pos
    positivity
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← sq,D.amp_sq,show D.E g x = D.pairing g g x by unfold E pairing; ring]
  exact D.pairing_le g g x

end Scales

end Mix

end PeriodicFronts
