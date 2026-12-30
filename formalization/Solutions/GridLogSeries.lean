module
public import Solutions.GridShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided enclosure of the odd logarithm series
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

def series (P : Band) (n : ℕ) : Band :=
  Nat.rec 0 (fun i S => S+(P.pow (2*i+1)).scale 1 (2*i+1)) n

def logPart (P : Band) (n : ℕ) : Band :=
  let S := series P n
  let E := (P.pow (2*n+1)).scale 9 8
  ⟨S.lo,S.hi+E.hi⟩

theorem Hit.series (hp : Hit P x) (n : ℕ) :
    Hit (Grid.series P n) (∑ i ∈ Finset.range n, x^(2*i+1)/(2*(i:ℝ)+1)) := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact exact_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs := (hp.pow (2*n+1)).quot (2*n+1)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hs
    exact ih.add hs

theorem one_third_remainder (hx : x ∈ Icc (0:ℝ) (1/3)) :
    1/(1-x^2) ≤ 9/8 := by
  have h := pow_le_pow_left₀ hx.1 hx.2 2
  exact (div_le_iff₀ (by linarith only [h] : 0 < 1-x^2)).mpr (by linarith only [h])

theorem Hit.logPart (hp : Hit P x) (hx : x ≤ 1/3) (n : ℕ) :
    Hit (Grid.logPart P n) (1/2*log ((1+x)/(1-x))) := by
  have ht : x < 1 := by linarith
  have hs := hp.series n
  refine ⟨hs.1.trans (sum_range_le_log_div hp.nn ht n),?_⟩
  have he := ((hp.pow (2*n+1)).scale 9 8).2
  norm_num only [Nat.cast_ofNat] at he
  have hu := mul_le_mul_of_nonneg_left (one_third_remainder ⟨hp.nn,hx⟩) (pow_nonneg hp.nn (2*n+1))
  rw [mul_one_div] at hu
  exact (log_div_le_sum_range_add hp.nn ht n).trans
    ((add_le_add hs.2 (hu.trans he)).trans_eq (Grid.add _ _).symm)

end Grid

end PeriodicFronts
