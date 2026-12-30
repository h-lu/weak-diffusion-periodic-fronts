module
public import Solutions.GridPivotFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The coefficient of the pressure difference
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open Stationary TrialFlow EndGap
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o : ℕ} {P Q R : Band}
variable {S : Frame}
variable {n₁ n₂ j₀ rate cap : ℕ}
variable {L U : Price}
variable {B : LocalTest} {K : Partition}
variable {F : CenterFloor} {J : ProjectFloor}

def coefficient (d : ℝ) (f : Shape) (w : ℝ → ℝ) :=
  Plan.gap d + 2*JointMass.radius d f w*scaledMass d

def Frame.coefficient (S : Frame) (i : ℕ) :=
  S.gap+2*atGrid i*S.mass

theorem Inside.coefficient (h : Inside d f S) (hn : Near d)
    (hi : val i ≤ JointMass.radius d f w) :
    val (S.coefficient i).lo ≤ Grid.coefficient d f w := by
  exact ((h.gap hn).add (((numeral 2).mul (grid i)).mul (h.mass hn))).1.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi two_pos.le) (scaled_pos hn).le))

theorem coefficient_pos (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    0 < coefficient d f w :=
  add_pos hn.1 (mul_pos (mul_pos two_pos (JointMass.radius_pos hn hf hw)) (scaled_pos hn))

theorem displacement (hn : Near d) (hf : f.Valid d) (hw : Speed w) :
    coefficient d f w * |TrialFlow.project d f w-center d f w| ≤ JointMass.cost d f w :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg two_pos.le
    (JointMass.radius_pos hn hf hw).le) (JointMass.mismatch_nonneg hn hf hw))

theorem radius_above (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : center d (G 0) w < TrialFlow.project d (G 0) w) :
    val S.radius.lo ≤ JointMass.radius d (G 0) w := by
  have hs := (order_above hp.near (hp.occurs.1 0) hp.speed ho).1
  rw [JointMass.radius,min_eq_left (sub_le_sub_left hs 1)]
  exact h.radius.1

theorem reduce_sq (ha : 0 < a) (ht : 0 ≤ t)
    (he : a*x^2 ≤ b*t^2) (hc : b ≤ a*k^2) (hk : 0 ≤ k) : x ≤ k*t := by
  apply le_of_sq_le_sq _ (mul_nonneg hk ht)
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ ha
  exact he.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (mul_assoc _ _ _))

end Grid

end PeriodicFronts
