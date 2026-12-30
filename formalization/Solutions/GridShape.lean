module
public import Solutions.GridBandLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Grid weights for a variable crossing and their total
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

structure Profile where
  low : ℕ
  cubic : ℕ
  edge : ℕ

def Profile.weight (F : Profile) : MeanTrace.Weight where
  a := val F.low + val F.cubic
  b := val F.cubic
  edge := val F.edge
  shape := nn _
  center := le_add_of_nonneg_left (nn _)
  exterior := nn _

def Profile.value (F : Profile) (z : ℕ) :=
  atGrid F.low + 3*atGrid F.cubic*(atGrid z*atGrid z)

def Profile.total (F : Profile) (z : ℕ) :=
  atGrid F.low*atGrid z + atGrid F.cubic*(atGrid z*atGrid z*atGrid z) + atGrid F.edge

def Profile.major (F : Profile) (rate s t z : ℕ) :=
  linearOK (atGrid F.low) (F.value z) rate s t z

variable (F : Profile)

theorem Profile.beginning : Hit (atGrid F.low) (F.weight.eval 0) := by
  simp only [MeanTrace.Weight.eval,MeanTrace.density,weight,add_sub_cancel_right,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  exact grid _

theorem Profile.evaluation (i : ℕ) : Hit (F.value i) (F.weight.eval (val i)) := by
  simp only [MeanTrace.Weight.eval,MeanTrace.density,weight,add_sub_cancel_right]
  exact (grid _).add (((numeral 3).mul (grid _)).mul (grid i).sq)

theorem Profile.total_hit (i : ℕ) : Hit (F.total i) (F.weight.total (val i)) := by
  simp only [MeanTrace.Weight.total,MeanTrace.amount,weight,add_sub_cancel_right]
  exact (((grid _).mul (grid i)).add ((grid _).mul (grid i).cube)).add (grid _)

theorem Profile.passed {rate s t z : ℕ} (hz : z ≤ base)
    (h : F.major rate s t z = true) :
    ResponseLine.Majorant F.weight (val rate) (val s) (val t) (val z) :=
  majorant hz F.beginning (F.evaluation z) h

end Grid

end PeriodicFronts
