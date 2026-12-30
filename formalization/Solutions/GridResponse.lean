module
public import Solutions.GridRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An upper enclosure for the rational response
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

def blendDown (i : ℕ) :=
  base + downRate (downMul i (base+downRate i 3 20)) 11 40

def numUp (i j : ℕ) := base + upRate (i+j) 3 20

def response (i j : ℕ) :=
  upDiv (numUp i j) (downMul (blendDown i) (blendDown j))

theorem den_pos (i j : ℕ) : 0 < val (downMul (blendDown i) (blendDown j)) := by
  apply pos
  refine base_pos.trans_le ?_
  rw [downMul,Nat.le_div_iff_mul_le base_pos]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem inner_down (i : ℕ) :
    val (base+downRate i 3 20) ≤ 1+3/20*val i := by
  rw [add,one,mul_comm (3/20:ℝ)]
  exact add_le_add le_rfl (by simpa only [Nat.cast_ofNat] using low_rate i 3 20)

theorem blend_down (i : ℕ) : val (blendDown i) ≤ RationalResponse.blend (val i) := by
  rw [blendDown,add,one,RationalResponse.blend]
  have hi := low_rate (downMul i (base+downRate i 3 20)) 11 40
  simp only [Nat.cast_ofNat] at hi
  have hu := mul_low (le_refl (val i)) (inner_down i)
  linarith only [hi,hu]

theorem num_up (i j : ℕ) :
    1+3/20*(val i+val j) ≤ val (numUp i j) := by
  have he := high_rate (i+j) 3 20
  rw [numUp,add,one]
  simp only [Nat.cast_ofNat,add] at he
  linarith only [he]

theorem response_up (i j : ℕ) :
    RationalResponse.factor (val i) (val j) ≤ val (response i j) :=
  div_high (den_pos i j) (num_up i j) (mul_low (blend_down i) (blend_down j))

end Grid

end PeriodicFronts
