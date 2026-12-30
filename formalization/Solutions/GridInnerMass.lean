module
public import Solutions.GridMassTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Strict tests for the interior mass on a spatial interval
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
variable {s₀ t₀ j₀ : ℕ}

def Frame.insideLow (S : Frame) (P : Band) (s₀ j i : ℕ) :=
  decide (j ≤ i ∧ i < base) &&
    ((P*S.mass).signed + (atGrid s₀).innerHi j i).lt (dist i).signed

def Frame.insideHigh (S : Frame) (P : Band) (s₀ i : ℕ) :=
  decide (i < base ∧ 0 < s₀) &&
    (dist i).signed.lt ((P*S.mass).signed+(atGrid s₀).lowerPoly.integral (atGrid i))

variable (h : Inside d f S) (hn : Near d)
include h hn

theorem Inside.low_test (hp : Hit P p) (he : S.insideLow P s₀ j i = true) :
    val i ∈ levels ∧ val j ∈ levels ∧ val j ≤ val i ∧
    p*scaledMass d + MassDistance.innerHi (val s₀) (val j) (val i) < distance (val i) := by
  simp only [Frame.insideLow,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hj,hi⟩,hc⟩ := he
  exact ⟨level hi,level (hj.trans_lt hi),mono hj,
    (((hp.mul (h.mass hn)).signed).add ((grid s₀).innerHi hi hj)).lt (dist_hit hi).signed hc⟩

theorem Inside.high_test (hp : Hit P p) (he : S.insideHigh P s₀ i = true) :
    val i ∈ levels ∧ 0 < val s₀ ∧
    distance (val i) < p*scaledMass d + MassDistance.below (val s₀) (val i) := by
  simp only [Frame.insideHigh,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hi,hs⟩,hc⟩ := he
  exact ⟨level hi,pos hs,(dist_hit hi).signed.lt
    ((hp.mul (h.mass hn)).signed.add ((grid s₀).below (grid i))) hc⟩

theorem Inside.inner_low (hf : f.Valid d) (hw : Speed w) (hp : Hit P p)
    (ht : 0 < p) (hs : p*Sweep.reach f ≤ val s₀)
    (he : S.insideLow P s₀ j i = true) :
    val i ∈ levels ∧ scaledMass d < content f w p (val i) := by
  obtain ⟨hi,hj,hji,h₁⟩ := h.low_test hn hp he
  have hh := MassDistance.inner_ceiling hf hw ht hs hj hi hji
  unfold MassDistance.defect at hh
  exact ⟨hi,lt_of_mul_lt_mul_left (by linarith only [hh,h₁] :
    p*scaledMass d < p*content f w p (val i)) ht.le⟩

theorem Inside.inner_high (hf : f.Valid d) (hw : Speed w) (hp : Hit P p)
    (hs : val s₀ ≤ p*Sweep.reach f) (he : S.insideHigh P s₀ i = true) :
    val i ∈ levels ∧ content f w p (val i) < scaledMass d := by
  obtain ⟨hi,ht,h₁⟩ := h.high_test hn hp he
  have hh := MassDistance.compare_below hf hw hi hi le_rfl ht hs
  have hu := pos_of_mul_pos_left (ht.trans_le hs) (Sweep.reach_pos hf).le
  unfold MassDistance.defect at hh
  exact ⟨hi,lt_of_mul_lt_mul_left (by linarith only [hh,h₁] :
    p*content f w p (val i) < p*scaledMass d) hu.le⟩

end Grid

end PeriodicFronts
