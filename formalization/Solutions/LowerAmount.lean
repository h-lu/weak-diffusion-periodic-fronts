module
public import Solutions.LowerTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Pressure estimates retaining the unspent part of the scaled deficit
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def required (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  JointMass.cost d f w + gap d * (project d f w-p)

def room (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  2*length f - (1+f.z sLow)*deficit d f w p (project d f w)

def transfer (d : ℝ) (f : Shape) :=
  √(length f / ratio d (f.z sLow))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hf hw

omit hf hw in
theorem room_pos_aux (hp : 0 < p) (hr : 0 < r) (ht : 0 ≤ t)
    (h : (p*r+t)*x ≤ 2*r*t) : 0 < 2*r-x := by
  apply pos_of_mul_pos_right _ (show 0 ≤ p*r+t from by positivity)
  linarith only [h,mul_pos hp (sq_pos_of_pos hr)]

theorem room_pos (hp : 0 < p) (hpq : p ≤ project d f w)
    (hl : press f w (f.z sLow) ≤ p) :
    0 < room d f w p :=
  room_pos_aux hp (length_pos hf) (variation_nonneg _ _) (saturated hf hw hp hpq hl)

include hn

theorem required_le (h : project d f w < center d f w) (p : ℝ) :
    required d f w p ≤ deficit d f w p (project d f w) := by
  rw [required,deficit]
  linarith only [JointMass.below hn hf hw h]

theorem integrated (h : project d f w < center d f w) (hp : 0 < p)
    (hpq : p ≤ project d f w) (hl : press f w (f.z sLow) ≤ p) :
    p*length f * ((1+f.z sLow) * required d f w p) ≤
      room d f w p * variation f w := by
  have hz := (hf.level low_band).1
  have hr := length_pos hf
  have hh := mul_le_mul_of_nonneg_left (required_le hn hf hw h p)
    (show 0 ≤ p * length f * (1+f.z sLow) from by positivity)
  unfold room
  linarith only [hh,saturated hf hw hp hpq hl]

theorem estimate (hr : Regular f w) (h : project d f w < center d f w)
    (hpq : p ≤ project d f w) (hl : press f w (f.z sLow) ≤ p) :
    p*length f * ((1+f.z sLow) * required d f w p) ≤
      room d f w p * transfer d f * (TrialFlow.trial d f w).No := by
  have hp := (press_pos hf hw (hf.level low_band)).trans_le hl
  exact (integrated hn hf hw h hp hpq hl).trans
    ((mul_le_mul_of_nonneg_left (CutCost.dist_norm hn hf hw hr)
      (room_pos hf hw hp hpq hl).le).trans_eq (mul_assoc _ _ _).symm)

end LowerPrice

end PeriodicFronts
