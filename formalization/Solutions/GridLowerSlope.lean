module
public import Solutions.GridLowerAt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A grid test for the lower displacement slope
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

def Frame.capacity (S : Frame) (P : Band) := S.reserve*P + S.radius.scale 1 2

theorem Inside.capacity (h : Inside d f S) (hn : Near d) (hp : Hit P p) :
    Hit (S.capacity P) (Grid.capacity d f p) := by
  have he := h.radius.quot 2
  rw [Nat.cast_ofNat] at he
  exact ((h.reserve hn).mul hp).add he

def Frame.lowerOK (S : Frame) (i j n : ℕ) :=
  let q := atGrid i
  let u := S.cap.small (S.capacity q)
  let b := 1+S.crossing
  let c := atGrid (S.coefficient j).lo
  let a := atGrid n
  decide (0 < i) &&
    (4*S.radius*u).le (q*q*(b*b*b*(c*c))*(a*a))

theorem lower_test (h : Inside d f S) (hn : Near d) (hf : f.Valid d) (hw : Speed w)
    (hj : val j ≤ JointMass.radius d f w) (he : S.lowerOK i j n = true) :
    4*(1-f.z sLow)*min (capLength d) (capacity d f (val i)) ≤
      val i^2*((1+f.z sLow)^3*coefficient d f w^2)*val n^2 := by
  have hu := h.cap.small (h.capacity hn (grid i))
  have hb := exact_one.add (h.crossing hf)
  have hc := grid (S.coefficient j).lo
  have hx := (((numeral 4).mul h.radius).mul hu).le
    (((grid i).sq.mul (hb.cube.mul hc.sq)).mul (grid n).sq)
    (Bool.and_eq_true_iff.mp he).2
  exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.nn (h.coefficient hn hj) 2)
      (pow_nonneg hb.nn _)) (sq_nonneg _)) (sq_nonneg _))

def Slope (d : ℝ) (f : Shape) (w : ℝ → ℝ) (n : ℕ) :=
  |TrialFlow.project d f w-center d f w| ≤ val n*(TrialFlow.trial d f w).No

theorem lower_slope (hp : Recur.Peak d w G) (h : Inside d (G 0) S)
    (ho : TrialFlow.project d (G 0) w < center d (G 0) w)
    (hi : val i ≤ TrialFlow.project d (G 0) w)
    (hj : val j ≤ JointMass.radius d (G 0) w) (he : S.lowerOK i j n = true) :
    Slope d (G 0) w n := by
  have hf := hp.occurs.1 0
  have hr := occurs_regular hp.occurs hp.near.low hp.speed 0
  have ht : 0 < val i := pos (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1)
  have hz := add_pos_of_pos_of_nonneg zero_lt_one (hf.level low_band).1
  have hc := coefficient_pos hp.near hf hp.speed
  exact reduce_sq (mul_pos (sq_pos_of_pos ht) (mul_pos (pow_pos hz _) (sq_pos_of_pos hc)))
    (CutCost.No_nonneg _ _ _) (lower_at hp.near hf hp.speed hr ho ht hi)
    (lower_test h hp.near hf hp.speed hj he) (nn _)

end Grid

end PeriodicFronts
