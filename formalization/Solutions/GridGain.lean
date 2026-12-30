module
public import Solutions.GridResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower enclosures for local mass and the quadratic spatial factor
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace Grid
open HighZone
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}
variable {i j n o e g₀ : ℕ}

def cubeDown (i : ℕ) := downMul i (downMul i i)
def fifthDown (i : ℕ) := downMul (cubeDown i) (downMul i i)
def gainDown (i : ℕ) :=
  downRate (i+downRate (cubeDown i) 1 3+downRate (fifthDown i) 1 5) 525 274

def radial (i j : ℕ) := downMul i (base-upMul j j)

theorem cube_down (i : ℕ) : val (cubeDown i) ≤ val i^3 :=
  (mul_low (le_refl (val i)) (lo_mul i i)).trans_eq (by ring)

theorem fifth_down (i : ℕ) : val (fifthDown i) ≤ val i^5 :=
  (mul_low (cube_down i) (lo_mul i i)).trans_eq (by ring)

theorem gain_down (i : ℕ) : val (gainDown i) ≤ gainAt (val i) := by
  have ha := low_rate (cubeDown i) 1 3
  have hb := low_rate (fifthDown i) 1 5
  have hc := low_rate (i+downRate (cubeDown i) 1 3+downRate (fifthDown i) 1 5) 525 274
  simp only [Nat.cast_one,Nat.cast_ofNat,add] at ha hb hc
  rw [gainDown,gainAt]
  linarith only [ha,hb,hc,cube_down i,fifth_down i]

theorem radial_down (i : ℕ) (hj : j ≤ base) :
    val (radial i j) ≤ val i*B (val j) := by
  have hh : val j ≤ 1 := (mono hj).trans_eq one
  rw [radial,B,sq]
  exact mul_sub_low ((mul_le_mul hh hh (nn j) zero_le_one).trans_eq (mul_one _))
    le_rfl (hi_mul j j)

end Grid

end PeriodicFronts
