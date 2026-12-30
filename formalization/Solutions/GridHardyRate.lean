module
public import Solutions.GridHardySlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A rational test of the normalized pressure estimate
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
variable {θ e : ℝ} {P₁ P₂ P₃ P₄ : Band}
variable {V₀ : Potential}

structure RateTest where
  potential : Potential
  width : ℕ
  cost : ℕ
  jump : ℕ
  slope : ℕ

def RateTest.ok (A : RateTest) (S : Frame) :=
  let b := 1+S.crossing
  let r := S.radius
  let e := 1/S.ceiling
  let m := atGrid A.potential.mass
  let k := atGrid A.potential.gain
  let s := atGrid A.jump
  let a := atGrid A.cost
  let p := atGrid A.slope
  A.potential.ok && decide (0 < S.ceiling.lo ∧ 0 < A.width ∧ 0 < A.jump) &&
    (atGrid A.width*(s*s)+b*r*(m*m)*(p*p)).le
      ((b*k*b*e*a*s).scale 1 2*(p*p))

variable {I : RateTest}

theorem Inside.reciprocal (h : Inside d f S) (hn : Near d) (hi : 0 < S.ceiling.lo) :
    Hit (1/S.ceiling) (1/Ceiling.scaled d) :=
  exact_one.div (h.ceiling hn) hi

theorem RateTest.bound (h : Inside d f S) (hn : Near d) (hf : f.Valid d)
    (he : I.ok S = true) : rateBound (1+f.z sLow) (1-f.z sLow)
      (1/Ceiling.scaled d) (val I.width) (val I.potential.gain)
      (val I.cost) (val I.jump) (val I.potential.mass) (val I.slope) := by
  simp only [RateTest.ok,Bool.and_eq_true,decide_eq_true_eq] at he
  have hb := exact_one.add (h.crossing hf)
  have hp := (grid I.slope).sq
  have hm := (grid I.potential.mass).sq
  have hx := (((((hb.mul (grid I.potential.gain)).mul hb).mul
    (h.reciprocal hn he.1.2.1)).mul (grid I.cost)).mul (grid I.jump)).quot 2
  rw [Nat.cast_ofNat] at hx
  exact (((grid I.width).mul (grid I.jump).sq).add (((hb.mul h.radius).mul hm).mul hp)).le
    (hx.mul hp) he.2

end Grid

end PeriodicFronts
