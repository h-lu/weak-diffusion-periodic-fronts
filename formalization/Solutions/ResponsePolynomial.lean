module
public import Solutions.ObservationRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An endpoint test for a polynomial of degree at most five
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace ResponseChord
open TrialFlow TraceCost ObservationRate Sweep ShareBound
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def value (a b c d e f x : ℝ) := a+x*(b+x*(c+x*(d+x*(e+x*f))))

def remainder (c d e f l x : ℝ) :=
  let k := -f
  let u := -(e+f)+l*k
  let v := -(d+e+f)+l*u
  let w := -(c+d+e+f)+l*v
  w+x*(v+x*(u+x*k))

def Positive (c d e f l : ℝ) :=
  let k := -f
  let u := -(e+f)+l*k
  let v := -(d+e+f)+l*u
  let w := -(c+d+e+f)+l*v
  0 ≤ k ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w

theorem chord (a b c d e f l x : ℝ) :
    (1-l)*value a b c d e f x =
      (1-x)*value a b c d e f l + (x-l)*value a b c d e f 1 +
      (1-l)*(x-l)*(1-x)*remainder c d e f l x := by
  unfold value remainder
  ring

theorem positive (a b c d e f : ℝ) (hl : l ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc l 1)
    (ha : 0 ≤ value a b c d e f l) (hb : 0 ≤ value a b c d e f 1)
    (hc : Positive c d e f l) : 0 ≤ value a b c d e f x := by
  have hn := hl.1.trans hx.1
  have hp := sub_pos.mpr hl.2
  have hi : 0 ≤ remainder c d e f l x := by
    exact add_nonneg hc.2.2.2 (mul_nonneg hn (add_nonneg hc.2.2.1
      (mul_nonneg hn (add_nonneg hc.2.1 (mul_nonneg hn hc.1)))))
  have hu := sub_nonneg.mpr hx.1
  have hv := sub_nonneg.mpr hx.2
  apply nonneg_of_mul_nonneg_right _ hp
  rw [chord]
  exact add_nonneg (add_nonneg (mul_nonneg hv ha) (mul_nonneg hu hb))
    (mul_nonneg (mul_nonneg (mul_nonneg hp.le hu) hv) hi)

end ResponseChord

end PeriodicFronts
