module
public import Solutions.TraceUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Test functions for the weighted derivative and value of a pressure deviation
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace TraceCost
open Stationary Green
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

/-- Constant test of the value and bounded measurable test of the gradient. -/
structure Test where
  base : ℝ
  slope : ℝ → ℝ
  meas : Measurable slope
  bound : ∃ C, ∀ t ∈ levels, |slope t| ≤ C

def point (x : ℝ) : Test where
  base := 1
  slope t := if t ≤ x then t else t-1
  meas := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_id (measurable_id.sub measurable_const)
  bound := by
    refine ⟨1,fun t ht => ?_⟩
    split
    · rw [abs_of_nonneg ht.1]
      exact ht.2.le
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith only [ht.1]

def mix (a : ℝ) (S : Test) (b : ℝ) (T : Test) : Test where
  base := a * S.base + b * T.base
  slope t := a * S.slope t + b * T.slope t
  meas := (measurable_const.mul S.meas).add (measurable_const.mul T.meas)
  bound := by
    obtain ⟨L,hL⟩ := S.bound
    obtain ⟨R,hR⟩ := T.bound
    refine ⟨|a| * L + |b| * R,fun t ht => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hL t ht) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hR t ht) (abs_nonneg _))

def summand (S T : Test) (x : ℝ) :=
  S.base*T.base + S.slope x * T.slope x * (1/B x)

def gram (z : ℝ) (S T : Test) := ∫ x in (0:ℝ)..z, summand S T x

def readAt (U : ℝ → ℝ) (S : Test) (x : ℝ) := S.base*U x + S.slope x * deriv U x

def read (z : ℝ) (U : ℝ → ℝ) (S : Test) := ∫ x in (0:ℝ)..z, readAt U S x

variable {U : ℝ → ℝ}

theorem Test.mult (S : Test) (ha : 0 ≤ a) (hb : b ∈ levels)
    (hi : IntervalIntegrable U volume a b) (hab : a ≤ b) :
    IntervalIntegrable (fun x => S.slope x * U x) volume a b := by
  obtain ⟨C,hC⟩ := S.bound
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi ⊢
  refine Integrable.bdd_mul hi (c := C) S.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact hC _ ⟨ha.trans hx.1.le,hx.2.trans_lt hb.2⟩

theorem read_int (hu : Smooth U) (S : Test) (ha : 0 ≤ a) (hb : b ∈ levels)
    (hab : a ≤ b) : IntervalIntegrable (readAt U S) volume a b := by
  have hi : Icc a b ⊆ levels := fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb.2⟩
  exact (((hu.cont.mono hi).intervalIntegrable_of_Icc hab).const_mul _).add
    (S.mult ha hb ((hu.diff.cont.mono hi).intervalIntegrable_of_Icc hab) hab)

theorem gram_int (S T : Test) (ha : 0 ≤ a) (hb : b ∈ levels)
    (hab : a ≤ b) : IntervalIntegrable (summand S T) volume a b := by
  have hi : Icc a b ⊆ levels := fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb.2⟩
  have hc : ContinuousOn (fun x => 1/B x) (Icc a b) :=
    continuousOn_const.div B_cont.continuousOn (fun _ hx => (B_pos (levels_open (hi hx))).ne')
  unfold summand
  simp only [mul_assoc]
  exact IntervalIntegrable.add intervalIntegrable_const
    (S.mult ha hb (T.mult ha hb (hc.intervalIntegrable_of_Icc hab) hab) hab)

end TraceCost

end PeriodicFronts
