module
public import Solutions.GridLogCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A lower and upper approximation for the exterior mass logarithm
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}

theorem mass_log_identity (hx : x ≤ 1) (hp : p = 2) (hq : q = p-x) :
    2 * log (p/q) = MassDistance.base x := by
  subst q p
  have hy : (2:ℝ)/(2-x) = (1-x/2)⁻¹ := by
    rw [← one_div (1-x/2)]
    apply (div_eq_div_iff (by linarith : 2-x ≠ 0) (by linarith : 1-x/2 ≠ 0)).mpr
    ring
  rw [hy,Real.log_inv,MassDistance.base]
  ring

theorem mass_log_general (hi : i < n) (hx : val i ≤ 1) (hn : val n = 2) :
    Hit (2 * logRatio n (n-i)) (MassDistance.base (val i)) := by
  have h₀ := ratio_log (Nat.sub_pos_of_lt hi) (Nat.sub_le n i)
  have h₁ := (numeral 2).mul h₀
  exact h₁.replace (mass_log_identity hx hn (sub hi.le))

theorem mass_log_mono (_hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    MassDistance.base x ≤ MassDistance.base y := by
  have ho := Real.log_le_log (by linarith only [hy.2] : 0 < 1-y/2)
    (by linarith only [h] : 1-y/2 ≤ 1-x/2)
  exact mul_le_mul_of_nonpos_left ho (by norm_num)

end Grid

end PeriodicFronts
