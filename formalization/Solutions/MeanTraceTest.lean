module
public import Solutions.BackPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An interior average with a free coefficient on the comparison value
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace MeanTrace
open Stationary Green TraceCost
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {U : ℝ → ℝ}

def bulk : Test where
  base := 1
  slope _ := 0
  meas := measurable_const
  bound := ⟨0, fun _ _ => by simp⟩

def test (a b x : ℝ) := mix a bulk (-b) (point x)

def project (z : ℝ) (S : Test) := mix 1 S (-(gram z S (point z)/distance z)) (point z)

def value (U : ℝ → ℝ) (z a b x : ℝ) := a * (∫ y in (0:ℝ)..z, U y) - b*U x

def variance (z a b x : ℝ) :=
  a^2*z - 2*a*b*z + b^2*(distance x+2*tailLog z x) -
    (a*z - b*firstCol z x)^2/distance z

theorem bulk_read (z : ℝ) (U : ℝ → ℝ) :
    read z U bulk = ∫ y in (0:ℝ)..z, U y := by
  simp [TraceCost.read,readAt,bulk]

theorem bulk_gram (z : ℝ) (S : Test) : gram z bulk S = z*S.base := by
  simp [gram,summand,bulk,intervalIntegral.integral_const,smul_eq_mul]

theorem test_read (hu : Smooth U) (hz : z ∈ levels) (he : U z = 0)
    (hx : x ∈ Icc 0 z) (a b : ℝ) :
    read z U (project z (test a b x)) = value U z a b x := by
  rw [project,test,read_mix hu hz,read_end hu hz he,read_mix hu hz,bulk_read,
    read_point hu hz hx,he,value]
  ring

theorem projection (hz : z ∈ levels) (hp : 0 < z) (S : Test) :
    gram z (project z S) (project z S) =
      gram z S S - gram z S (point z)^2/distance z := by
  rw [project,gram_square hz,gram_last hz (right_mem_Icc.mpr hz.1),col_last]
  have hi := dist_pos hz hp
  field_simp
  ring

theorem test_norm (hz : z ∈ levels) (hp : 0 < z) (hx : x ∈ Icc 0 z) (a b : ℝ) :
    gram z (project z (test a b x)) (project z (test a b x)) = variance z a b x := by
  rw [projection hz hp,test,gram_square hz,gram_mix hz,bulk_gram,bulk_gram,bulk_gram,
    gram_last hz hx,gram_point hz hx hx le_rfl]
  simp only [variance,bulk,point,firstCol]
  ring

end MeanTrace

end PeriodicFronts
