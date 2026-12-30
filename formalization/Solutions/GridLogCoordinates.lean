module
public import Solutions.GridLogRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Spatial distance and the two logarithms in the mean test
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

def dist (i : ℕ) := (logRatio (base+i) (base-i)).scale 1 2

def tail (i j : ℕ) := logSum i - logSum j

def column (i j : ℕ) := dist j + tail i j

theorem level (hi : i < base) : val i ∈ levels :=
  ⟨nn _,(strict hi).trans_eq one⟩

theorem closed (hi : i ≤ base) : val i ∈ Icc (0:ℝ) 1 :=
  ⟨nn _,(mono hi).trans_eq one⟩

theorem dist_hit (hi : i < base) : Hit (dist i) (distance (val i)) := by
  rw [Reset.distance_log (level hi)]
  have h := (ratio_difference (Nat.sub_pos_of_lt hi)
    (show base-i ≤ base+i by omega)).quot 2
  rw [add,sub hi.le,one,Nat.cast_ofNat] at h
  exact h

theorem tail_hit (h : j ≤ i) : Hit (tail i j) (TraceCost.tailLog (val i) (val j)) :=
  (log_sum _).sub (log_sum _) (Real.log_le_log
    (add_pos_of_pos_of_nonneg one_pos (nn _)) (add_le_add le_rfl (mono h)))

theorem column_hit (hi : i < base) (h : j ≤ i) :
    Hit (column i j) (TraceCost.firstCol (val i) (val j)) :=
  (dist_hit (h.trans_lt hi)).add (tail_hit h)

def distBand (P : Band) : Band := ⟨(dist P.lo).lo,(dist P.hi).hi⟩

theorem Hit.distance (hp : Hit P x) (hi : P.hi < base) :
    Hit (distBand P) (Stationary.distance x) := by
  have hl := hp.ok.trans_lt hi
  have hx : x ∈ levels := ⟨hp.nn,hp.2.trans_lt (level hi).2⟩
  exact ⟨(dist_hit hl).1.trans
    (Reset.distance_inc.monotoneOn (level hl) hx hp.1),
    (Reset.distance_inc.monotoneOn hx (level hi) hp.2).trans (dist_hit hi).2⟩

end Grid

end PeriodicFronts
