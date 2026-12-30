module
public import Solutions.GridDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the two endpoints of the displacement interval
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

def lowerCheck (a z t : ℕ) :=
  let A := atGrid a
  let Z := atGrid z
  let T := atGrid t
  decide (0 < a ∧ 0 < z ∧ base ≤ t) &&
    ((T-1)*(A+Z*T)).le (A*T*(Z*Z))

def upperCheck (a t : ℕ) :=
  let A := atGrid a
  let T := atGrid t
  decide (a ≤ point 50000 ∧ base ≤ t) && T.le ((T-A)*(T-A))

theorem lower_checked (hn : Near d) (hf : f.Valid d)
    (ha : val i ≤ scaledMass d) (hz : val j ≤ f.z sLow) (h : lowerCheck i j n = true) :
    val n ≤ Sweep.reach f := by
  simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hj,ht⟩,he⟩ := h
  have ht' : 1 ≤ val n := one.symm.trans_le (mono ht)
  have hh := Observation.lower hn hf (right_mem_Icc.mpr (zero_le_one' ℝ))
  rw [Cubic.level_one] at hh
  exact displace_lower (pos hi) (pos hj) (Sweep.reach_ge hf) ha hz hh
    ((((grid n).sub exact_one ht').mul ((grid i).add ((grid j).mul (grid n)))).le
      (((grid i).mul (grid n)).mul (grid j).sq) he)

theorem upper_checked (hn : Near d) (hf : f.Valid d)
    (ha : scaledMass d ≤ val i) (h : upperCheck i n = true) : Sweep.reach f ≤ val n := by
  simp only [upperCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,ht⟩,he⟩ := h
  have hh : val i ≤ 1/2 := (mono hi).trans ((single _).trans_le (by norm_num))
  have ht' : 1 ≤ val n := one.symm.trans_le (mono ht)
  exact displace_upper (Sweep.reach_ge hf) ht' hh ha (Observation.reach_bound hn hf)
    ((grid n).le ((grid n).sub (grid i) (by linarith only [hh,ht'])).sq he)

end Grid

end PeriodicFronts
