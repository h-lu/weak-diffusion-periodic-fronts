module
public import Solutions.LowerSpreadNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A width-sensitive transfer for downward displacements
-/

@[expose] public noncomputable section
namespace PeriodicFronts
open Real Set Filter MeasureTheory Plan
open scoped Topology ContDiff
set_option autoImplicit false

namespace LowerPrice
open TrialFlow Radial Moving UpperPrice
variable {d k m M s t x y z u v a b c l r τ ρ H X V C δ T p q : ℝ} {f g : Shape} {w : ℝ → ℝ}
  {A : Sample d} {W : Window} {G : ℝ → Shape}

def allowance (d : ℝ) (f : Shape) (w : ℝ → ℝ) (p : ℝ) :=
  2*length f-3/4*((1+f.z sLow)*deficit d f w p (project d f w))

variable (hn : Near d) (hf : f.Valid d) (hw : Speed w)
include hn hf hw


omit hn in
theorem allowance_pos (hp : 0 < p) (hpq : p ≤ project d f w)
    (hl : press f w (f.z sLow) ≤ p) : 0 < allowance d f w p :=
  room_pos_aux (show 0 < 4*p/3 by positivity) (length_pos hf)
    (spread_nonneg f w 0 p) (saturation hf hw hp hpq hl le_rfl)

theorem shift_estimate (hr : Regular f w) (h : project d f w < center d f w)
    (hpq : p ≤ project d f w) (hl : press f w (f.z sLow) ≤ p) :
    p*length f*((1+f.z sLow)*required d f w p) ≤
      allowance d f w p * tariff d f p * (TrialFlow.trial d f w).No := by
  have hp := (press_pos hf hw (hf.level low_band)).trans_le hl
  have hz := (hf.level low_band).1
  have h₁ := length_pos hf
  have hh := mul_le_mul_of_nonneg_left (required_le hn hf hw h p)
    (show 0 ≤ p * length f * (1+f.z sLow) from by positivity)
  rw [mul_assoc (allowance _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (spread_bound hn hf hw hr hp)
    (allowance_pos hf hw hp hpq hl).le)
  unfold allowance
  linarith only [hh,saturation hf hw hp hpq hl (shift_pos hn hf).le]

omit hn hf hw in
theorem at_peak (hs : Recur.Peak d w G) (h : project d (G 0) w < center d (G 0) w)
    (hpq : p ≤ project d (G 0) w) (hl : press (G 0) w ((G 0).z sLow) ≤ p) :
    let g := G 0
    p*length g*((1+g.z sLow)*required d g w p) ≤
      allowance d g w p * tariff d g p * (TrialFlow.trial d g w).No :=
  shift_estimate hs.near (hs.occurs.1 0) hs.speed
    (occurs_regular hs.occurs hs.near.low hs.speed 0) h hpq hl

end LowerPrice

end PeriodicFronts
